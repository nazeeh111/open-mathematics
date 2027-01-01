"""Planar exterior Dirichlet CFIE for disjoint, smooth counterclockwise walls.

A periodic logarithmic product rule treats both layer kernels. No interior
equivalent sources or fitted boundary samples enter this data generator.
"""

import numpy as np
from scipy import special
from scipy.linalg import solve


def radial_wall(count, radius, phases=(), amplitudes=(), center=0j):
    """Return points plus first and second derivatives as complex arrays.

    The boundary radius is radius + sum a_l cos(l t + phase_l), from l=2.
    """
    if (
        type(count) is not int
        or count % 2
        or count < 16
        or not np.isfinite([radius, center, *phases, *amplitudes]).all()
        or radius <= sum(map(abs, amplitudes))
    ):
        raise ValueError("even grid and a strictly positive radius bound required")
    t = 2 * np.pi * np.arange(count) / count
    r = np.full(count, radius, dtype=float)
    d = np.zeros_like(t)
    dd = d.copy()
    for l, (a, b) in enumerate(zip(amplitudes, phases, strict=True), 2):
        phase = l * t + b
        r += a * np.cos(phase)
        d -= l * a * np.sin(phase)
        dd -= l * l * a * np.cos(phase)
    unit = np.exp(1j * t)
    return center + r * unit, (d + 1j * r) * unit, (dd + 2j * d - r) * unit


def _kernel(k, x, wall, coupling, self_block):
    y, d, dd = wall
    speed = abs(d)
    normal = -1j * d / speed
    m = len(y)
    diff = x[:, None] - y[None, :]
    r = abs(diff)
    if self_block:
        np.fill_diagonal(r, 1)
    if np.min(r) < 1e-14:
        raise ValueError("distinct quadrature sites required")
    cos = (diff * normal.conj()).real / r
    kr = k * r
    single = 0.25j * special.hankel1(0, kr)
    double = 0.25j * k * special.hankel1(1, kr) * cos
    kernel = double - 1j * coupling * single
    if not self_block:
        return (2 * np.pi / m) * kernel * speed
    # Split off log(4 sin^2((t-s)/2)), whose nonzero Fourier coefficients
    # are -1/abs(l). The diagonal limit includes the speed inside the log.
    logpart = (-k * special.jv(1, kr) * cos + 1j * coupling * special.jv(0, kr)) / (4 * np.pi)
    idx = (np.arange(m)[:, None] - np.arange(m)[None, :]) % m
    sine2 = 4 * np.sin(np.pi * np.arange(m) / m) ** 2
    sine2[0] = 1
    smooth = kernel - logpart * np.log(sine2[idx])
    np.fill_diagonal(logpart, 1j * coupling / (4 * np.pi))
    ds = (dd * normal.conj()).real / (4 * np.pi * speed**2)
    ss = 0.25j - (np.log(k * speed / 2) + np.euler_gamma) / (2 * np.pi)
    np.fill_diagonal(smooth, ds - 1j * coupling * ss)
    symbol = np.zeros(m)
    symbol[1:] = -2 * np.pi / np.abs(np.fft.fftfreq(m, 1 / m)[1:])
    logweights = np.fft.ifft(symbol).real
    return (logweights[idx] * logpart + (2 * np.pi / m) * smooth) * speed


def far_field(k, incident, receivers, walls, *, coupling=None):
    """Complex far field from one incident angle in radians. Receivers in radians."""
    coupling = k if coupling is None else coupling
    rec = np.asarray(receivers, dtype=float)
    if not (
        k > 0
        and coupling > 0
        and np.isfinite([k, incident, coupling]).all()
        and rec.ndim == 1
        and len(rec) > 0
        and np.isfinite(rec).all()
        and walls
    ):
        raise ValueError("invalid wave settings")
    for wall in walls:
        if (
            len(wall) != 3
            or np.shape(wall) != (3, len(wall[0]))
            or len(wall[0]) < 16
            or len(wall[0]) % 2
            or not np.isfinite(wall).all()
            or min(abs(wall[1])) <= 0
        ):
            raise ValueError("regular smooth parametrization on an even grid required")
    pts = np.concatenate([w[0] for w in walls])
    mat = np.block(
        [
            [_kernel(k, w[0], y, coupling, i == j) for j, y in enumerate(walls)]
            for i, w in enumerate(walls)
        ]
    )
    mat.flat[:: len(pts) + 1] += 0.5
    rhs = -np.exp(1j * k * (pts * np.exp(-1j * incident)).real)
    density = solve(mat, rhs)
    dr = np.concatenate([w[1] for w in walls])
    normal = -1j * dr / abs(dr)
    ds = np.concatenate([2 * np.pi * abs(w[1]) / len(w[0]) for w in walls])
    h = np.exp(-1j * rec[:, None])
    factor = np.exp(0.25j * np.pi) / np.sqrt(8 * np.pi * k)
    wave = np.exp(-1j * k * (h * pts).real)
    out = factor * ((-1j * k * (h * normal).real - 1j * coupling) * wave) @ (density * ds)
    if not np.isfinite(out).all():
        raise ArithmeticError("nonfinite far field")
    return out, float(np.linalg.norm(mat @ density - rhs) / np.linalg.norm(rhs))
