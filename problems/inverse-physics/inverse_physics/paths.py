"""A practical pressure-path experiment on a planar image.

This floating-point diagnostic uses radial Taylor polynomials and a grid
search, not the all-chains algorithm and precision schedule in one-tone.tex.
It may leak through the boundary. The returned map is not a certificate.
"""

from math import comb, factorial

import numpy as np
from scipy import ndimage, special


def continue_inward(
    k,
    angle,
    far,
    *,
    cutoff=18,
    order=22,
    seed=2.1,
    steps=((1.56, 13), (0.88, 8)),
    radii=271,
    angles=400,
):
    """Uniform complex far samples starting on the positive x axis."""
    f = np.asarray(far, complex)
    if not (
        np.isfinite([k, angle, seed]).all()
        and k > 0
        and seed > 0
        and f.ndim == 1
        and np.isfinite(f).all()
        and type(cutoff) is int
        and 1 <= cutoff < len(f) / 2
        and type(order) is int
        and 1 <= order <= 50
        and radii >= 8
        and angles >= 8
    ):
        raise ValueError("invalid angular data or continuation settings")
    steps = list(steps)
    last, degree = seed, order
    for pos, num in steps:
        if not (0 < pos < last and type(num) is int and 0 <= num < degree):
            raise ValueError("radii and Taylor orders must strictly decrease")
        last, degree = pos, num
    rad = np.linspace(0, seed, radii)
    th = 2 * np.pi * np.arange(angles) / angles
    l = np.arange(-cutoff, cutoff + 1)
    coeff = np.fft.fft(f)[l] / len(f) * np.sqrt(np.pi * k / 2) * np.exp(0.25j * np.pi) * 1j**l
    h = special.hankel1(l[None, :] + np.arange(-order, order + 1)[:, None], k * seed)
    # Coefficients in powers of seed minus radius. The Hankel derivative
    # recurrence only needs a finite order window at the seed circle.
    b = np.array(
        [
            (-k / 2) ** j
            / factorial(j)
            * sum((-1) ** v * comb(j, v) * h[order - j + 2 * v] for v in range(j + 1))
            for j in range(order + 1)
        ]
    )
    c = (b * coeff) @ np.exp(1j * l[:, None] * th[None, :])
    vals = np.zeros((radii, angles), complex)
    for pos, num in steps + [(0, None)]:
        within = (rad <= seed) & (rad >= pos)
        vals[within] = np.vander(seed - rad[within], len(c), increasing=True) @ c
        if num is not None:
            d = seed - pos
            c = np.array(
                [
                    sum(comb(j, i) * c[j] * d ** (j - i) for j in range(i, len(c)))
                    for i in range(num + 1)
                ]
            )
        seed = pos
    vals += np.exp(1j * k * rad[:, None] * np.cos(th[None, :] - angle))
    if not np.isfinite(vals).all():
        raise ArithmeticError("unstable continuation")
    return rad, th, vals


def pressure_map(k, angle, far, *, size=281, extent=1.52, **settings):
    """Return the normalized proximity to a zero on a square search window."""
    if not (type(size) is int and size >= 9 and 0 < extent < settings.get("seed", 2.1)):
        raise ValueError("invalid image grid")
    rad, th, u = continue_inward(k, angle, far, **settings)
    norm = np.hypot(
        abs(np.gradient(u, rad[1] - rad[0], axis=0)),
        abs(np.roll(u, 1, axis=1) - np.roll(u, -1, axis=1))
        / (2 * (th[1] - th[0]) * np.maximum(rad[:, None], 0.025)),
    )
    quality = np.where((abs(u) > 5) | (norm > 40), 0, abs(u) / np.hypot(norm, 0.07 + abs(u) * 1.5))
    quality = np.column_stack([quality, quality[:, 0]])
    x = np.linspace(-extent, extent, size)
    xx, yy = np.meshgrid(x, -x)
    rr = np.hypot(xx, yy)
    az = np.mod(np.arctan2(yy, xx), 2 * np.pi)
    grid = ndimage.map_coordinates(quality, [rr / rad[1], az / th[1]], order=1, mode="nearest")
    # Points beyond the outer circle are assumed free in this finite experiment.
    grid[rr > rad[-1]] = 1.0
    return grid


def trace_and_fill(quality, threshold=0.022, *, extent=1.52, rolling=0.15):
    """Reach from free perimeter sites and fill holes too small to hold a ball."""
    z = np.asarray(quality, float)
    if not (
        z.ndim == 2
        and z.shape[0] == z.shape[1]
        and len(z) > 2
        and np.isfinite(z).all()
        and 0 <= threshold < 1
        and 0 < rolling < extent
    ):
        raise ValueError("finite square grid and positive fill radius required")
    allowed = z > threshold
    seed = allowed.copy()
    seed[1:-1, 1:-1] = False
    if not seed.any():
        raise ValueError("no admissible perimeter witness")
    reached = ndimage.binary_propagation(seed, mask=allowed)
    spacing = 2 * extent / (len(z) - 1)
    centers = ndimage.distance_transform_edt(~reached) * spacing > rolling
    if centers.any():
        estimate = ndimage.distance_transform_edt(~centers) * spacing <= rolling
    else:
        estimate = np.zeros_like(reached)
    return reached, estimate


def buffered_estimate(k, angle, far, *, cutoff, threshold, extent=1.52, rolling=0.15, **settings):
    """Experimental guard band, then distance correction at the reported wall.

    Known-noise experimental settings are in benchmarks/buffered_protocol.json.
    No coverage certificate is returned. The correction can understate solid area.
    """
    quality = pressure_map(k, angle, far, extent=extent, cutoff=cutoff, **settings)
    reached, guarded = trace_and_fill(quality, threshold, extent=extent, rolling=rolling)
    spacing = 2 * extent / (len(quality) - 1)
    estimate = ndimage.distance_transform_edt(guarded) * spacing > threshold
    return reached, estimate, quality
