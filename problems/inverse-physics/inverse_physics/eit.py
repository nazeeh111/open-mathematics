"""Disk multipoles and a Galerkin solver for the complete electrode model.

The tank is the unit disk with unit background conductivity. Impedances use
the corresponding surface units. This solver uses no FEM routines or meshes.
"""

from dataclasses import dataclass
from math import comb

import numpy as np
from scipy.linalg import cho_factor, cho_solve, solve


@dataclass(frozen=True)
class Disk:
    center: complex
    radius: float
    contrast: float  # sigma - 1

    def __post_init__(self):
        if (
            not np.isfinite([self.center, self.radius, self.contrast]).all()
            or not 0 < self.radius < 1 - abs(self.center)
            or self.contrast <= -1
        ):
            raise ValueError("disk must be interior with positive conductivity")

    def mapped(self, z):
        """Exact round image under w -> (w+z)/(1+conj(z)*w)."""
        if not abs(z) < 1:
            raise ValueError("map center outside disk")
        c, a = self.center, self.radius
        den = abs(1 + z.conjugate() * c) ** 2 - abs(z * a) ** 2
        return Disk(
            ((c + z) * (1 + z * c.conjugate()) - z * a * a) / den,
            a * (1 - abs(z) ** 2) / den,
            self.contrast,
        )


def pair(a, h, angle, q, location=0j):
    if h <= a:
        raise ValueError("the disks must have a gap")
    return tuple(Disk(t * h * np.exp(1j * angle), a, q).mapped(location) for t in (-1, 1))


def _operators(disks, modes, order):
    """Taylor, negative Laurent and mutual translation matrices."""
    n = len(disks) * order
    t = np.zeros((n, modes), complex)
    d = np.zeros((modes, n), complex)
    b = np.zeros((n, n), complex)
    p = np.zeros(n)
    for j, disk in enumerate(disks):
        c, a, q = disk.center, disk.radius, disk.contrast
        for other in disks[:j]:
            if abs(c - other.center) <= a + other.radius:
                raise ValueError("multipoles require strictly disjoint disks")
        for m in range(1, order + 1):
            i = j * order + m - 1
            p[i] = q / (2 + q)
            # binomial(l,m) a^m c^(l-m) by recurrence
            term = a**m
            for l in range(m, modes + 1):
                t[i, l - 1] = term
                d[l - 1, i] = term * m / l
                term *= c * (l + 1) / (l + 1 - m)
            for k, other in enumerate(disks):
                if j == k:
                    continue
                gap = c - other.center
                for l in range(1, order + 1):
                    b[i, k * order + l - 1] = (
                        comb(l + m - 1, m) * (-a / gap) ** m * (other.radius / gap) ** l
                    )
    return t, d, b, p


def voltage_coefficients(disks, coefficients, order=16, *, correction_only=False):
    """Drive columns real(sum f_n exp(i n theta)), starting at n=1.

    Circular transmission gives an antilinear reflection. The unknown negative
    Laurent coefficients are determined by a real block linear system.
    """
    f = np.asarray(coefficients, dtype=complex)
    if f.ndim != 2 or not f.size or not np.isfinite(f).all() or order < 1:
        raise ValueError("expected a finite modes-by-drives array and positive order")
    modes = f.shape[0]
    disks = tuple(disks)
    incident = f / np.arange(1, modes + 1)[:, None]
    if not disks:
        return np.zeros_like(incident) if correction_only else incident
    t, d, b, p = _operators(disks, modes, order)
    left = np.eye(len(p)) + p[:, None] * (t.conj() @ d)
    anti = p[:, None] * b.conj()
    rhs = -p[:, None] * (t @ incident).conj()
    plus, minus = left + anti, left - anti
    mat = np.block([[plus.real, -minus.imag], [plus.imag, minus.real]])
    sol = solve(mat, np.vstack([rhs.real, rhs.imag]))
    coeff = sol[: len(p)] + 1j * sol[len(p) :]
    delta = 2 * (d @ coeff).conj()
    return delta if correction_only else incident + delta


def modes_matrix(n):
    """Orthonormal columns cos(θ), sin(θ), cos(2θ), sin(2θ), ..."""
    a = np.eye(n, dtype=complex) / np.sqrt(np.pi)
    return np.stack((a, -1j * a), axis=-1).reshape(n, 2 * n)


def modal_loss(disks, n=8, order=16, padding=64):
    if n < 1 or padding < 0:
        raise ValueError("bad modal dimensions")
    f = np.pad(modes_matrix(n), ((0, padding), (0, 0)))
    change = voltage_coefficients(disks, f, order, correction_only=True)
    return -np.pi * (f.conj().T @ change).real


def balanced(n):
    return np.eye(n) - np.full((n, n), 1 / n)


def _symmetrize(a, tol=2e-7):
    if not np.isfinite(a).all() or np.linalg.norm(a - a.T) > tol * max(np.linalg.norm(a), 1e-14):
        raise ArithmeticError("reciprocity check failed, increase truncation")
    return (a + a.T) / 2


class PanelTank:
    """CEM Galerkin solver. Unknowns are net sub-electrode currents."""

    def __init__(
        self,
        count=16,
        panels=8,
        fraction=0.5,
        contact=0.04,
        phase=0.0,
        direction=1,
        modes=1536,
        correction=72,
    ):
        if (
            count < 2
            or panels < 1
            or not 0 < fraction <= 1
            or direction not in (-1, 1)
            or not 1 <= correction <= modes
            or not np.isfinite(phase)
        ):
            raise ValueError("invalid array geometry or Fourier truncation")
        self.count, self.panels = count, panels
        self.contact = np.broadcast_to(np.array(contact, float), (count,)).copy()
        if not np.isfinite(self.contact).all() or np.any(self.contact <= 0):
            raise ValueError("contact impedances must be positive")
        theta = phase + direction * 2 * np.pi * np.arange(count) / count
        w = fraction * 2 * np.pi / count / panels
        self.width = w
        self.centers = (theta[:, None] + (np.arange(panels) - (panels - 1) / 2) * w).ravel()
        self.collect = np.repeat(np.eye(count), panels, axis=0)
        n = np.arange(1, modes + 1)[:, None]
        f = np.exp(-1j * n * self.centers) * np.sinc(n * w / (2 * np.pi)) / np.pi
        self.f = f[:correction].copy()
        self.kernel = np.pi * (f.conj().T @ (f / n)).real
        self.kernel += np.diag(np.repeat(self.contact, panels) / w)
        self.project = balanced(count)

    def response(self, disks=(), order=14, return_flux=False):
        """Return the zero-mean electrode resistance matrix and optionally panel flux."""
        a = self.kernel
        if disks:
            anomaly = voltage_coefficients(disks, self.f, order, correction_only=True)
            a = a + np.pi * (self.f.conj().T @ anomaly).real
        modes = cho_solve(cho_factor(_symmetrize(a)), self.collect)
        v = solve(self.collect.T @ modes, self.project, assume_a="pos")
        r = _symmetrize(self.project @ v)
        if return_flux:
            j = modes @ v
            if np.max(np.abs(self.collect.T @ j - self.project)) > 1e-8:
                raise ArithmeticError("charge conservation failed")
            return r, j
        return r

    def background_gradient(self, points, modes=180):
        """Complex gradient u_x - i u_y for every mean-free terminal drive."""
        z = np.asarray(points, complex).reshape(-1)
        if np.max(abs(z)) >= 1 or modes < 1:
            raise ValueError("gradient evaluation requires interior points")
        n = np.arange(1, modes + 1)[:, None]
        f = np.exp(-1j * n * self.centers) * np.sinc(n * self.width / (2 * np.pi)) / np.pi
        _, j = self.response(return_flux=True)
        return (z[:, None] ** (n.T - 1)) @ (f @ j)


def power_drives(count, phase=0.0):
    t = phase + 2 * np.pi * np.arange(count) / count
    base = np.array([np.cos(t), np.sin(t), np.cos(2 * t)]).T
    return np.column_stack([base, base[:, [0, 0, 1]] + base[:, [1, 2, 2]]]) / (
        np.sqrt(count / 2) * np.array([1, 1, 1, np.sqrt(2), np.sqrt(2), np.sqrt(2)])
    )


def optimal_power(r1, r2, allowed=None):
    """Best balanced unit Euclidean current on an optional subset of electrodes."""
    a = np.asarray(r1, float)
    b = np.asarray(r2, float)
    if a.ndim != 2 or a.shape[0] != a.shape[1] or b.shape != a.shape:
        raise ValueError("two same-size square matrices required")
    ids = np.arange(len(a)) if allowed is None else np.asarray(allowed, int)
    if (
        ids.ndim != 1
        or len(ids) < 2
        or len(set(ids)) != len(ids)
        or np.min(ids) < 0
        or np.max(ids) >= len(a)
    ):
        raise ValueError("choose two or more distinct in-range electrodes")
    basis = np.linalg.qr(np.eye(len(ids))[:, :-1] - np.eye(len(ids))[:, -1:])[0]
    diff = _symmetrize(a - b, 1e-6)
    values, vectors = np.linalg.eigh(basis.T @ diff[np.ix_(ids, ids)] @ basis)
    i = np.argmax(abs(values))
    drive = np.zeros(len(a))
    drive[ids] = basis @ vectors[:, i]
    return float(abs(values[i])), drive
