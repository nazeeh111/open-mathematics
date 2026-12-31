"""Planar current from far data, and inverse tracing from an enclosing circle.

This numerical experiment uses *one* cylindrical expansion centre.  It has no
claim of convergence inside a singularity circle. The continuation, even
where it converges, is ill conditioned. The exact theorem allows moving germs.
"""

import numpy as np
from scipy import special
from scipy.interpolate import RectBivariateSpline


def coefficients(k, far, slope, order):
    """Uniform azimuths starting at zero, outgoing exp(ikr)/sqrt(r)."""
    f, df = np.asarray(far, complex), np.asarray(slope, complex)
    if not (
        np.isfinite(k)
        and k > 0
        and type(order) is int
        and order > 0
        and f.ndim == 1
        and df.shape == f.shape
        and len(f) > 2 * order
        and np.isfinite(f).all()
        and np.isfinite(df).all()
    ):
        raise ValueError("invalid circular far field, slope, wavenumber or order")
    m = np.arange(-order, order + 1)
    factor = (1j**m) * np.sqrt(np.pi * k / 2) * np.exp(0.25j * np.pi) / len(f)
    a = factor * np.fft.fft(f)[m]
    return m, a, factor * np.fft.fft(df)[m] + a / (2 * k)


def field_grid(k, incident_angle, modes, radii, angles):
    """Evaluate u, v=du/dk, radial and tangential components of W, and div W."""
    m, a, da = modes
    r, theta = np.asarray(radii)[:, None], np.asarray(angles)[None, :]
    if not (np.min(r) > 0 and np.isfinite(incident_angle)):
        raise ValueError("positive radii and finite incident angle required")
    pr, pt = np.cos(theta - incident_angle), -np.sin(theta - incident_angle)
    incident = np.exp(1j * k * r * pr)
    ang = np.exp(1j * m[:, None] * theta)
    x = k * r
    h = special.hankel1(m, x)
    dh = special.h1vp(m, x)
    ddh = (m * m / x**2 - 1) * h - dh / x
    us = a * h
    vs = da * h + r * a * dh
    u = incident + us @ ang
    v = 1j * r * pr * incident + vs @ ang
    du_r = 1j * k * pr * incident + (k * a * dh) @ ang
    du_t = 1j * k * pt * incident + ((1j * m) * us) @ ang / r
    aux = (1j - x * pr) * incident
    dv_r = pr * aux + ((k * da + a) * dh + x * a * ddh) @ ang
    dv_t = pt * aux + ((1j * m) * vs) @ ang / r
    wr = (v * du_r.conj() - u.conj() * dv_r).real
    wt = (v * du_t.conj() - u.conj() * dv_t).real
    return u, v, wr, wt, 2 * k * abs(u) ** 2


class Current:
    """Interpolate the measured current on a polar grid, with no wall supplied."""

    def __init__(self, k, angle, far, slope, order, inner, outer, nr=256, nt=512):
        if not (0 < inner < outer and nr >= 16 and nt >= 24 and nt > 2 * order):
            raise ValueError("invalid interpolation domain")
        modes = coefficients(k, far, slope, order)
        self.inner, self.outer = float(inner), float(outer)
        radii = np.linspace(inner, outer + 0.03, nr)
        angles = np.arange(-5, nt + 6) * (2 * np.pi / nt)
        grid = field_grid(k, angle, modes, radii, angles)[2:]
        if not all(np.all(np.isfinite(a)) for a in grid):
            raise ArithmeticError("unstable angular continuation")
        self.interps = [RectBivariateSpline(radii, angles, a) for a in grid]

    def polar(self, r, th):
        """Vectorized wr, wt, f at a list of pairs."""
        a = np.mod(th, 2 * np.pi)
        return np.array([fn(r, a, grid=False) for fn in self.interps])

    def trace(self, n, checkpoints, step=0.02, floor=0.005, cap=1.0, offset=0.5):
        """Follow backward tubes; record area and production by change of variables.

        Reparameterize time via ds = g dt, g = f + floor + cap * |W|.
        At a sphere return or the inner trust cutoff a tube terminates.
        No absorption of angular data into the hidden boundary model is used.
        """
        cuts = np.asarray(checkpoints, float)
        if not (
            n > 0
            and step > 0
            and floor > 0
            and cap >= 0
            and len(cuts)
            and np.all(np.diff(np.r_[0.0, cuts]) > 0)
        ):
            raise ValueError("choose positive numerical controls and increasing times")
        theta = (np.arange(n) + offset) * (2 * np.pi / n)
        r = np.full(n, self.outer)
        wr = self.polar(r, theta)[0]
        weights = wr * (2 * np.pi * self.outer / n)
        start = weights > 0
        area_total = np.pi * self.outer**2
        flux = float(weights.sum())
        weights = weights[start]
        z = np.array([r[start], theta[start], *np.zeros((2, start.sum()))])
        y0 = z.copy()
        active = np.ones(len(weights), bool)
        quit_inner = np.zeros(len(weights), bool)
        trajectories, rows = [], []

        def velocity(x):
            wr, wt, f = self.polar(*x[:2])
            f = np.maximum(f, 0)
            g = floor + f + cap * np.hypot(wr, wt)
            return np.array([-wr / g, -wt / (g * x[0]), -f / g, np.exp(x[2]) / g])

        now = 0.0
        for stop in cuts:
            iters = max(1, int(np.ceil((stop - now) / step - 1e-9)))
            ds = (stop - now) / iters
            for _ in range(iters):
                ix = np.flatnonzero(active)
                if ix.size == 0:
                    break
                a = z[:, ix]
                b = velocity(a)
                c = velocity(a + ds * b / 2)
                d = velocity(a + ds * c / 2)
                e = velocity(a + ds * d)
                az = a + ds * (b + 2 * c + 2 * d + e) / 6
                inside = az[0] <= self.inner
                left = az[0] >= self.outer
                terminated = left | inside
                if terminated.any():
                    s = np.where(inside, self.inner, self.outer)[terminated]
                    q = (s - a[0, terminated]) / (az[0, terminated] - a[0, terminated])
                    az[:, terminated] = a[:, terminated] + q * (
                        az[:, terminated] - a[:, terminated]
                    )
                    active[ix[terminated]] = False
                    quit_inner[ix[inside]] = True
                z[:, ix] = az
            now = stop
            trajectories.append(z[:2].copy())
            area = float(weights @ z[3])
            production = float(weights @ (1.0 - np.exp(z[2])))
            rows.append(
                dict(
                    s=float(stop),
                    active=int(active.sum()),
                    cutoff=int(quit_inner.sum()),
                    swept_area=area,
                    remaining_disk=area_total - area,
                    production=production,
                    flux=flux,
                )
            )
        return np.stack([y0[:2], *trajectories]), rows


def radial_scan(k, angle, far, order, radii, angles, slope=None, slope_weight=1.0):
    """Minimize reconstructed modulus on each ray with local quadratic refinement.

    A single-valued radial description is assumed. A boundary minimizer at the
    search limits is reported. The returned mismatch is a sampled diagnostic,
    not an absolute error bound or evidence that a continuation prior holds.
    """
    radii = np.asarray(radii, float)
    angles = np.asarray(angles, float)
    if not (
        radii.ndim == angles.ndim == 1
        and len(radii) >= 3
        and len(angles)
        and np.all(np.diff(radii) > 0)
        and np.isfinite(radii).all()
        and np.isfinite(angles).all()
        and np.isfinite(slope_weight)
        and slope_weight >= 0
    ):
        raise ValueError("use increasing radii, finite angles and a nonnegative weight")
    supplied = slope is not None
    modes = coefficients(k, far, slope if supplied else np.zeros_like(far), order)
    u, v = field_grid(k, angle, modes, radii, angles)[:2]
    power = abs(u) ** 2
    if supplied:
        power += (slope_weight * abs(v)) ** 2
    if not np.isfinite(power).all():
        raise ArithmeticError("unstable continuation")
    j = np.arange(len(angles))
    i = np.argmin(power, axis=0)
    edge = (i == 0) | (i == len(radii) - 1)
    values = radii[i].copy()
    mid = i[~edge]
    col = j[~edge]
    x0 = radii[mid]
    dm, dp = radii[mid - 1] - x0, radii[mid + 1] - x0
    lm = (power[mid - 1, col] - power[mid, col]) / dm
    lp = (power[mid + 1, col] - power[mid, col]) / dp
    denom = 2 * (lp - lm)
    dx = np.divide(lp * dm - lm * dp, denom, out=np.zeros_like(x0), where=denom > 0)
    values[~edge] += np.clip(dx, dm, dp)
    return values, np.sqrt(power[i, j]), edge


def coefficient_error(k, order, r, angular_error):
    """Bound scalar field error from in-band uniform far-sample perturbations.

    The omitted series tail and aliasing of the exact signal are extra errors.
    """
    if not (k > 0 and r > 0 and type(order) is int and order > 0 and angular_error >= 0):
        raise ValueError("invalid coefficient error parameters")
    return float(
        angular_error
        * np.sqrt(np.pi * k / 2)
        * np.linalg.norm(special.hankel1(np.arange(-order, order + 1), k * r))
    )
