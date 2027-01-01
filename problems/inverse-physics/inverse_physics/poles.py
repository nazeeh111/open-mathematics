"""Narrow perturbations of the disk and their boundary-wave signatures.

Wall data are positive rational residues at real poles. The generator
clusters quadrature sites without changing the physical wall. The disk
linearization uses only Fourier propagation and the pole coefficients.
"""

from math import factorial

import numpy as np
from scipy import special


def pair(m, smoothness, width, *, weight=1.0):
    """Two m-pole lists differing by a single fraction of order 2m.

    Each row holds a pole and its residue. Add the corresponding fractions
    to the same exterior disk map. Width lies in (0,1/(2m)).
    """
    if (
        type(m) is not int
        or m < 1
        or not np.isfinite([smoothness, width, weight]).all()
        or smoothness <= 2 * m
        or not 0 < width < 1 / (2 * m)
        or weight <= 0
    ):
        raise ValueError("invalid pole order, regularity, width or weight")
    rows = np.array(
        [
            (
                1 - j * width,
                weight * width ** (smoothness + 1) / (factorial(j - 1) * factorial(2 * m - j)),
            )
            for j in range(1, 2 * m + 1)
        ]
    )
    if np.any(rows[:, 0] >= 1) or np.any(rows[:, 1] <= 0):
        raise ArithmeticError("unresolved input at this precision")
    return rows[::2].copy(), rows[1::2].copy()


def _poles(terms):
    p = np.asarray(terms, float)
    if (
        p.ndim != 2
        or p.shape[1] != 2
        or not np.isfinite(p).all()
        or np.any(abs(p[:, 0]) >= 1)
        or np.any(p[:, 1] <= 0)
    ):
        raise ValueError("positive radius and residues and strictly interior real poles required")
    return p.T


def _read(radius, terms):
    c, b = _poles(terms)
    if not np.isfinite(radius) or radius <= 0:
        raise ValueError("positive finite disk radius required")
    if (b / (1 - abs(c)) ** 2).sum() >= radius:
        raise ValueError("sufficient injectivity bound failed")
    return c, b


def wall(radius, terms, sites, *, cluster=0.0, offset=0.0):
    """Exact position, velocity and acceleration after a circle automorphism."""
    c, b = _read(radius, terms)
    if (
        type(sites) is not int
        or sites < 3
        or not np.isfinite([cluster, offset]).all()
        or not abs(cluster) < 1
    ):
        raise ValueError("invalid site count, cluster or offset")
    xi = np.exp(2j * np.pi * (np.arange(sites) + offset) / sites)
    den = 1 + cluster * xi
    t = (xi + cluster) / den
    dt = 1j * xi * (1 - cluster**2) / den**2
    ddt = -xi * (1 - cluster**2) * (1 - cluster * xi) / den**3
    inv = 1 / (t[:, None] - c)
    dz = radius - inv**2 @ b
    ddz = 2 * inv**3 @ b
    return radius * t + inv @ b, dz * dt, ddz * dt**2 + dz * ddt


def series(terms, count):
    """First count negative coefficients, not including scale and translation."""
    poles, residues = _poles(terms)
    if type(count) is not int or count < 1:
        raise ValueError("positive integer order required")
    return poles[None, :] ** np.arange(count)[:, None] @ residues


def velocity_coefficients(poles, order):
    """Expansion of 1/prod(t-pole) in negative powers, including repeated poles.

    The first entry is order one. Unit-circle poles give a distributional
    velocity. Avoid subtracting two nearly equal coefficient lists.
    """
    q = np.asarray(poles, complex)
    if (
        q.ndim != 1
        or len(q) < 1
        or not np.isfinite(q).all()
        or np.any(abs(q) > 1)
        or type(order) is not int
        or order < len(q)
    ):
        raise ValueError("one or more poles in the closed unit disk and sufficient order required")
    b = np.zeros(order, dtype=complex)
    b[len(q) - 1] = 1
    for c in q:
        for i in range(len(q), order):
            b[i] += c * b[i - 1]
    return b


def disk_response(k, radius, incident, receivers, poles, *, modes=26):
    """Shape derivative for velocity 1/prod(t-pole) on a disk.

    Complex outputs use the exp(ikr)/sqrt(r) convention. The truncated
    Fourier convolution is independent of the boundary-integral solver.
    """
    theta = np.asarray(receivers, float)
    if (
        theta.ndim != 1
        or theta.size < 1
        or not np.isfinite(theta).all()
        or not np.isfinite([k, radius, incident]).all()
        or min(k, radius) <= 0
        or type(modes) is not int
        or modes < 3
    ):
        raise ValueError("invalid wave or order")
    index = np.arange(-modes, modes + 1)
    response = velocity_coefficients(poles, 2 * modes - 1)
    # The normal trace of v is Re(v/t) at the disk.
    normal = np.r_[response[::-1] / 2, [0, 0, 0], response.conj() / 2]
    h = special.hankel1(abs(index), k * radius)
    q = (-2j / (np.pi * radius)) * 1j ** abs(index) * np.exp(-1j * incident * index) / h
    trace = -normal[index[:, None] - index[None, :] + 2 * modes] @ q
    amplitudes = np.sqrt(2 / (np.pi * k)) * np.exp(-0.25j * np.pi) * (-1j) ** abs(index) * trace / h
    out = np.exp(1j * theta[:, None] * index) @ amplitudes
    if not np.isfinite(out).all():
        raise ArithmeticError("truncation not resolved at this precision")
    return out
