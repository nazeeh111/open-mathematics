"""Sound-soft far fields. Analytical partial waves and independent collocation.

The phase convention is exp(i k p.x) and an outgoing scattered asymptotic
exp(i k r) F(direction)/r^((d-1)/2). Complex observations are phase referenced.
"""

import numpy as np
from scipy import special
from scipy.linalg import lstsq
from scipy.spatial.distance import cdist


def circle(n, offset=0.0):
    t = 2 * np.pi * (np.arange(n) + offset) / n
    return np.column_stack([np.cos(t), np.sin(t)])


def fibonacci_sphere(n):
    z = 1 - 2 * (np.arange(n) + 0.5) / n
    t = np.pi * (3 - np.sqrt(5)) * np.arange(n)
    r = np.sqrt(1 - z * z)
    return np.column_stack([r * np.cos(t), r * np.sin(t), z])


def _directions(k, incident, receivers):
    p, h = np.asarray(incident, float), np.asarray(receivers, float)
    if not (
        np.isfinite(k)
        and k > 0
        and p.shape in ((2,), (3,))
        and h.ndim == 2
        and h.shape[1] == len(p)
        and len(h)
        and abs(np.linalg.norm(p) - 1) < 1.0e-10
        and np.max(abs(np.linalg.norm(h, axis=1) - 1)) < 1.0e-10
    ):
        raise ValueError("positive frequency and unit incident/receiver vectors required")
    return p, h


def ball(k, radius, incident, receivers, center=None, order=None):
    """Return the complete sampled pattern and analytic frequency derivative."""
    p, h = _directions(k, incident, receivers)
    c = np.zeros_like(p) if center is None else np.array(center, float)
    if c.shape != p.shape or not np.isfinite(c).all() or not radius > 0:
        raise ValueError("invalid ball")
    x = k * radius
    degree = int(np.ceil(x + 8 * np.cbrt(x) + 12)) if order is None else int(order)
    if degree < 0:
        raise ValueError("negative partial wave order")
    l = np.arange(degree + 1)
    cos = np.clip(h @ p, -1, 1)
    if len(p) == 2:
        hh = special.hankel1(l, x)
        ratio = special.jv(l, x) / hh
        dratio = (-2j / (np.pi * k) / hh) / hh
        basis = np.cos(np.arccos(cos)[:, None] * l)
        basis[:, 1:] *= 2
        factor = -np.sqrt(2 / (np.pi * k)) * np.exp(-0.25j * np.pi)
        dfactor = -factor / (2 * k)
    else:
        j = special.spherical_jn(l, x)
        hh = j + 1j * special.spherical_yn(l, x)
        ratio = j / hh
        dratio = (-1j * radius / (x * x) / hh) / hh
        basis = (2 * l + 1) * special.eval_legendre(l, cos[:, None])
        factor = 1j / k
        dfactor = -factor / k
    offset = (p - h) @ c
    phase = np.exp(1j * k * offset)
    f = phase * factor * (basis @ ratio)
    df = phase * (dfactor * (basis @ ratio) + factor * (basis @ dratio)) + 1j * offset * f
    if not np.isfinite(f).all() or not np.isfinite(df).all():
        raise ArithmeticError("partial wave cutoff outside stable range")
    return f, df


def radial_sphere(k, radius):
    """Incoming regular monopole sin(kr)/(kr) in 3D. This is NOT a plane wave."""
    if not (k > 0 and radius > 0):
        raise ValueError("positive wavenumber and radius required")
    f = (np.exp(-2j * k * radius) - 1) / (2j * k)
    return f, -radius * np.exp(-2j * k * radius) / k - f / k


def collocation(k, incident, receivers, boundary, sources, check=None, rcond=1.0e-13):
    """Method of fundamental solutions, with user-supplied interior point sources.

    The held-out boundary is used only for evaluating residuals. Geometries
    must place every source inside the actual obstacle. No radius is inferred.
    """
    p, h = _directions(k, incident, receivers)
    x, y = np.asarray(boundary, float), np.asarray(sources, float)
    if (
        x.ndim != 2
        or y.ndim != 2
        or x.shape[1] != len(p)
        or y.shape[1] != len(p)
        or len(x) < len(y)
        or not len(y)
    ):
        raise ValueError("use at least as many boundary sites as interior sources")

    def matrix(z):
        dist = cdist(z, y)
        if np.min(dist) <= 0:
            raise ValueError("a source coincides with an evaluation point")
        if len(p) == 2:
            return 0.25j * special.hankel1(0, k * dist)
        return np.exp(1j * k * dist) / (4 * np.pi * dist)

    rhs = -np.exp(1j * k * (x @ p))
    weights, _, rank, singular = lstsq(matrix(x), rhs, cond=rcond)
    far_scale = (
        0.25j * np.sqrt(2 / (np.pi * k)) * np.exp(-0.25j * np.pi)
        if len(p) == 2
        else 1 / (4 * np.pi)
    )
    far = far_scale * (np.exp(-1j * k * (h @ y.T)) @ weights)
    info = {
        "rank": int(rank),
        "sources": len(y),
        "retained_condition": float(singular[0] / singular[rank - 1]),
    }
    if check is not None:
        z = np.asarray(check, float)
        info["boundary_max"] = float(np.max(abs(matrix(z) @ weights + np.exp(1j * k * (z @ p)))))
    return far, info
