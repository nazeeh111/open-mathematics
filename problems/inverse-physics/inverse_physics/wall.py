"""Reconstruct a homogeneous planar tank from one voltage trace.

The perimeter is 2*pi. Apply outward Neumann data -sin(t) where t is physical
arclength. The input samples are taken at t=2*pi*i/m and use a common gauge.
This local Fourier iteration is distinct from the global net in the proof.
The result is a numerical proposal and carries no certification of uniqueness.
"""

from dataclasses import dataclass

import numpy as np
from scipy.interpolate import CubicSpline


@dataclass(frozen=True)
class Wall:
    boundary: np.ndarray
    area: float
    angular_speed: np.ndarray
    iterations: int
    residual: float
    min_real_derivative: float


def _interpolator(values):
    theta = np.linspace(0, 2 * np.pi, len(values) + 1)
    return CubicSpline(theta, np.r_[values, values[0]], bc_type="periodic", extrapolate="periodic")


def _spectrum(trace, cutoff, count):
    # Ignore the ambiguous Nyquist bin on an even measurement grid.
    coeffs = np.fft.fft(trace) / len(trace)
    buf = np.zeros(count, dtype=complex)
    buf[1 : cutoff + 1] = coeffs[1 : cutoff + 1]
    buf[-cutoff:] = coeffs[-cutoff:]
    return np.fft.ifft(buf * count).real


def recover(trace, cutoff=None, samples=256, grid=2048, limit=100, tolerance=5e-12):
    """Fit an orientation preserving angle lift by cancelling negative modes.

    Rotation and translation are free. Output locations correspond to equal
    physical arclength labels, starting at t=0. A poor fit or violation of the
    sufficient positive-real-derivative test raises an exception.
    """
    u = np.asarray(trace)
    if u.ndim != 1 or len(u) < 5 or not np.isrealobj(u) or not np.isfinite(u).all():
        raise ValueError("at least five finite real voltages are required")
    cut = (len(u) - 1) // 2 if cutoff is None else cutoff
    if type(cut) is not int or cut < 1 or cut > (len(u) - 1) // 2:
        raise ValueError("cutoff must be between one and the last paired frequency")
    if type(grid) is not int or grid < max(128, 8 * cut) or grid % 2:
        raise ValueError(
            "an even internal grid of at least 128 points and eight per mode is required"
        )
    if (
        type(samples) is not int
        or samples < 3
        or type(limit) is not int
        or limit < 1
        or not (0 < tolerance < 0.01)
    ):
        raise ValueError("invalid sample count, iteration limit or tolerance")
    theta = np.arange(grid) * (2 * np.pi / grid)
    unit = np.exp(1j * theta)
    b = _interpolator(_spectrum(u, cut, grid) + np.sin(theta))
    w = np.zeros(grid)
    k = np.fft.fftfreq(grid, 1 / grid)
    # Enforce a low-pass band on the internal correction only to suppress
    # aliasing. The data themselves are already truncated to cut.
    order = grid // 3
    for it in range(1, limit + 1):
        field = 1j * unit * (np.expm1(1j * w) - 1j * w) + b(theta + w)
        neg = np.fft.fft(field) / grid
        out = np.zeros(grid, complex)
        out[-order:-1] = neg[1 - order :]
        step = 2 * np.fft.ifft(out * grid).real - w
        if not np.isfinite(step).all() or np.max(abs(step)) > 1.8:
            raise ValueError("unstable change of angle")
        if np.max(abs(step)) < tolerance:
            break
        w += 0.85 * step
    else:
        raise ValueError("inverse angle iteration failed to converge")
    speed = 1 + np.fft.ifft(1j * k * np.fft.fft(w)).real
    if np.min(speed) < 1.0e-3:
        raise ValueError("arclength lift is not increasing")
    h = np.fft.fft(np.log(speed))
    h[1 : grid // 2] *= 2
    h[grid // 2 :] = 0
    derivative = np.exp(np.fft.ifft(h))
    if not np.isfinite(derivative).all() or np.min(derivative.real) <= 0:
        raise ValueError("injectivity safeguard failed")
    c = np.fft.fft(derivative)[: grid // 2] / grid
    coeff = np.zeros(grid, dtype=complex)
    q = np.arange(1, len(c) + 1)
    coeff[1 : len(c) + 1] = c / q
    wall = np.fft.ifft(coeff * grid)
    angle = theta + w
    f = CubicSpline(
        np.r_[angle, angle[0] + 2 * np.pi],
        np.r_[wall, wall[0]],
        bc_type="periodic",
        extrapolate="periodic",
    )
    boundary = f(np.arange(samples) * (2 * np.pi / samples))
    boundary -= boundary.mean()
    area = np.pi * np.sum(np.abs(c) ** 2 / q)
    target = 1j * np.exp(1j * angle) + b(angle)
    residual = np.linalg.norm(np.fft.fft(target)[grid // 2 + 1 :]) / grid
    return Wall(boundary, float(area), speed, it, float(residual), float(np.min(derivative.real)))
