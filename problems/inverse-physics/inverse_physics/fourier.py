"""Two real currents with one-sided complex angular spectrum.

A nonzero negative spectrum rules out a single round disk in the ideal model.
The numerical fit is a local inverse with residuals, not an exact pole search.
"""

import numpy as np
from scipy.optimize import least_squares

from .eit import Disk, voltage_coefficients


def leakage(v):
    """Input columns contain amplitudes of real cos/sin combined drive voltages."""
    c, s = v[:, 0], v[:, 1]
    return (c + 1j * s) / 2, (c.conj() + 1j * s.conj()) / 2


def drive(n):
    f = np.zeros((n, 2), complex)
    f[:2, 0] = [1, 2]
    f[:2, 1] = -1j * f[:2, 0]
    return f


def multipoles(disks, n=40, order=20):
    return leakage(voltage_coefficients(disks, drive(n), order))


def single_trace(disk, n=12, grid=128, tol=1e-14):
    """Iterated circle reflections. Return positive modes and a series tail bound.

    The bound is for the series on the sample grid and excludes FFT aliasing.
    """
    if not grid > 2 * n or tol <= 0:
        raise ValueError("need positive tolerance and a resolved grid")
    p = disk.contrast / (2 + disk.contrast)
    r, c = disk.radius, disk.center
    z = np.exp(2j * np.pi * np.arange(grid) / grid)
    w = z
    trace = z + z * z
    weight = 1
    for k in range(1, 1025):
        w = c + r * r * w / (1 - c.conjugate() * w)
        weight *= -p
        trace = trace + 2 * weight * (w + w * w)
        tail = 4 * abs(weight * p) / (1 - abs(p))
        if tail < tol:
            return (np.fft.fft(trace) / grid)[1 : n + 1], tail
    raise ArithmeticError("slow reflection series; use the multipole solver")


def fit_single(positive, negative, n=8):
    """Estimate a disk using two measured voltage traces and test for leakage."""
    pos, neg = (np.asarray(a, complex) for a in (positive, negative))
    if (
        pos.shape != neg.shape
        or pos.ndim != 1
        or not 2 <= n <= len(pos)
        or not np.isfinite(pos).all()
        or not np.isfinite(neg).all()
    ):
        raise ValueError("two equal-length finite spectra required")

    def unpack(x):
        r = 1 / (1 + np.exp(-x[2]))
        v = x[0] + 1j * x[1]
        return Disk((1 - r) * v / np.sqrt(1 + abs(v) ** 2), r, np.expm1(x[3]))

    def res(x):
        val, _ = single_trace(unpack(x), n)
        return np.r_[(val - pos[:n]).real, (val - pos[:n]).imag]

    sols = [
        least_squares(
            res,
            [0, 0, -1.5, t],
            bounds=([-8, -8, -6, -3], [8, 8, 2, 3]),
            max_nfev=120,
            ftol=1e-13,
            xtol=1e-13,
            gtol=1e-13,
        )
        for t in (1.0, -1.0)
    ]
    sol = min(sols, key=lambda s: s.cost)
    bg = np.zeros_like(pos)
    bg[:2] = 1
    signal = np.hypot(np.linalg.norm(pos - bg), np.linalg.norm(neg))
    if signal < 1e-12:
        raise ValueError("response too close to background for a disk fit")
    disk = unpack(sol.x)
    return dict(
        center=[float(disk.center.real), float(disk.center.imag)],
        radius=float(disk.radius),
        conductivity=float(1 + disk.contrast),
        converged=bool(sol.success),
        relative_fit_residual=float(
            np.hypot(np.linalg.norm(sol.fun), np.linalg.norm(neg[:n])) / signal
        ),
        relative_negative_spectrum=float(np.linalg.norm(neg) / signal),
    )
