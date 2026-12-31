"""Planar sound-soft ellipse scattering by separated angular modes.

Geometry arguments use physical coordinates and angles in radians. For nearly
circular shapes use the disk evaluator or control truncation independently.
"""

import numpy as np
from scipy import special
from scipy.integrate import solve_ivp
from scipy.optimize import least_squares

from .waves import _directions


def radial_pair(indices, q, radius, odd=False):
    """Evaluate normalized radial modes, repairing cancelling first-kind sums.

    The angular reflection parity gives regular initial data on the focal
    segment. Continue bad factors outward and normalize by the second solution.
    The latter and the normalization are still inputs, so the post-check alone
    is not a measure of absolute accuracy.
    """
    ids = np.asarray(indices, dtype=int)
    first, second, val = (
        (special.mathieu_modsem1, special.mathieu_modsem2, special.mathieu_b)
        if odd
        else (special.mathieu_modcem1, special.mathieu_modcem2, special.mathieu_a)
    )
    j, jp = first(ids, q, radius)
    y, yp = second(ids, q, radius)
    if not np.isfinite(y).all() or not np.isfinite(yp).all():
        raise ArithmeticError("nonfinite second-kind Mathieu data")
    discrepancy = abs(j * yp - y * jp - 2 / np.pi)
    fix = ~np.isfinite(discrepancy) | (discrepancy > 1.0e-10)
    if np.any(fix):
        lam = val(ids[fix], q)

        def rhs(x, z):
            u = z.reshape(-1, 2)
            return np.stack((u[:, 1], (lam - 2 * q * np.cosh(2 * x)) * u[:, 0]), axis=1).ravel()

        sol = solve_ivp(
            rhs,
            (0.0, radius),
            np.tile([0.0, 1.0] if odd else [1.0, 0.0], len(lam)),
            method="DOP853",
            rtol=5.0e-12,
            atol=1.0e-13,
        )
        if not sol.success:
            raise ArithmeticError(sol.message)
        d = sol.y[:, -1].reshape(-1, 2)
        wr = d[:, 0] * yp[fix] - d[:, 1] * y[fix]
        if not np.all(np.isfinite(wr)) or np.any(wr == 0):
            raise ArithmeticError("singular normalization")
        j[fix] = 2 / np.pi * d[:, 0] / wr
        jp[fix] = 2 / np.pi * d[:, 1] / wr
    if not np.all(np.abs(j * yp - y * jp - 2 / np.pi) < 1.0e-9):
        raise ArithmeticError("Mathieu radial factors lost their Wronskian")
    return j, y, discrepancy


def ellipse(k, major, minor, angle, center, incident, receivers, order=None):
    """A complex pattern with the same outgoing convention as waves.ball."""
    p, h = _directions(k, incident, receivers)
    c = np.asarray(center, float)
    if (
        len(p) != 2
        or c.shape != (2,)
        or not np.all(np.isfinite(c))
        or not 0 < minor < major
        or not np.isfinite([k, major, minor, angle]).all()
    ):
        raise ValueError("expected a proper planar ellipse and finite center")
    focus = np.sqrt((major - minor) * (major + minor))
    radius = np.arccosh(major / focus)
    q = 0.25 * (k * focus) ** 2
    count = int(np.ceil(k * major + 5 * np.cbrt(k * major) + 6)) if order is None else order
    if type(count) is not int or count < 1:
        raise ValueError("order must be a positive integer")
    mode = np.arange(count + 1)[:, None]
    directions = np.vstack([p, h])
    degrees = np.degrees(np.arctan2(directions[:, 1], directions[:, 0]) - angle)
    coeff = np.zeros(len(h), complex)
    for indices, angular, odd in [
        (mode, special.mathieu_cem, False),
        (mode[1:], special.mathieu_sem, True),
    ]:
        w = angular(indices, q, degrees)[0]
        j, y, _ = radial_pair(indices, q, radius, odd)
        coeff += np.sum(w[:, 1:] * w[:, :1] * j / (j + 1j * y), axis=0)
    out = (
        -2
        * np.sqrt(2 / (np.pi * k))
        * np.exp(-0.25j * np.pi)
        * np.exp(1j * k * ((p - h) @ c))
        * coeff
    )
    if not np.isfinite(out).all():
        raise ArithmeticError("unstable Mathieu evaluation")
    return out


def fit_ellipse(k, incident, receivers, readings, initial, *, order=16):
    """Local least-squares fit of (cx, cy, major, minor, angle).

    This finite-data estimate assumes a noncircular ellipse. Its residual
    must not be interpreted as a uniqueness or coverage certificate.
    """
    p, h = _directions(k, incident, receivers)
    y = np.asarray(readings, complex)
    if y.shape != (len(h),) or not np.isfinite(y).all() or len(y) < 3:
        raise ValueError("one finite complex amplitude per receiver, at least three")
    if len(initial) != 5 or not np.all(np.isfinite(initial)) or not initial[2] > initial[3] > 0:
        raise ValueError("center, two decreasing positive semiaxes and angle required")
    a, b = initial[2:4]
    x0 = np.array([*initial[:2], np.log(b), np.log(a - b), initial[4]])

    def unpack(x):
        b, g = np.exp(x[2:4])
        return [x[0], x[1], b + g, b, x[4]]

    def residual(x):
        v = unpack(x)
        z = ellipse(k, v[2], v[3], v[4], v[:2], p, h, order) - y
        return np.r_[z.real, z.imag]

    result = least_squares(residual, x0, xtol=2.0e-12, ftol=2.0e-12, gtol=2.0e-12, max_nfev=60)
    if not result.success:
        raise ArithmeticError("ellipse optimization did not converge")
    return np.array(unpack(result.x)), float(np.linalg.norm(result.fun) / np.sqrt(len(y)))


def angular_continuation(readings, cutoff, values):
    """Truncated Laurent extension of complex data at uniform angular receivers.

    The second output is the operator norm bound on pointwise errors given
    only the common absolute tolerance, divided by that tolerance. The
    bound concerns error amplification and omits truncation bias.
    """
    data = np.asarray(readings, complex)
    a = np.atleast_1d(np.asarray(values, complex))
    if (
        type(cutoff) is not int
        or cutoff < 0
        or data.ndim != 1
        or 2 * cutoff >= len(data)
        or not np.isfinite(data).all()
        or a.ndim != 1
        or not np.isfinite(a).all()
        or np.any(abs(a) == 0)
    ):
        raise ValueError("unpaired cutoff, invalid data or zero Laurent argument")
    l = np.arange(-cutoff, cutoff + 1)
    weights = a[:, None] ** l
    if not np.all(np.isfinite(weights)):
        raise ArithmeticError("continuation weights exceed the numerical range")
    coeff = np.fft.fft(data) / len(data)
    return weights @ coeff[l], np.sum(np.abs(weights), axis=1)
