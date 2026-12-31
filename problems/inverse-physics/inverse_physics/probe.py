"""Planar scattering of a Dirichlet disk and a penetrable probe.

The plane wave travels along the positive x axis. The receiver measures
the backward amplitude or its intensity. An intentionally different control
uses J0 incidence and angular averaging. Local expansions use Graf translation.
"""

import numpy as np
from scipy.special import h1vp, hankel1, jv, jvp


def amp(k):
    return np.sqrt(2 / (np.pi * k)) * np.exp(-0.25j * np.pi)


def diagonal(k, radius, distance, order=95):
    """Regular point-source diagonal for a centered Dirichlet disk."""
    if not (k > 0 and 0 < radius < distance and type(order) is int and order >= 0):
        raise ValueError("point must be exterior")
    l = np.arange(order + 1)
    t = (
        jv(l, k * radius)
        * hankel1(l, k * distance)
        / hankel1(l, k * radius)
        * hankel1(l, k * distance)
    )
    out = -0.25j * (2 * t.sum() - t[0])
    if not np.isfinite(out):
        raise ArithmeticError("unstable diagonal cutoff")
    return complex(out)


class DiskProbe:
    def __init__(self, k, radius, center=0j, order=18, radial=False):
        self.k, self.radius, self.center = float(k), float(radius), complex(center)
        if not (
            np.isfinite(k)
            and k > 0
            and radius > 0
            and np.isfinite(radius)
            and np.isfinite(self.center)
            and type(order) is int
            and order >= 1
        ):
            raise ValueError("invalid parameters")
        if radial and center != 0:
            raise ValueError("radial validation assumes a centered disk")
        self.radial = radial
        self.m = np.arange(-order, order + 1)
        self.wall = hankel1(self.m, k * radius)
        self.disk = -jv(self.m, k * radius)
        self.initial = self.disk * self.incoming(self.center)
        if not np.isfinite(self.wall).all():
            raise ArithmeticError("unstable disk expansion")

    def incoming(self, c):
        if self.radial:
            return jv(-self.m, self.k * abs(c)) * np.exp(-1j * self.m * np.angle(c))
        return (1j**self.m) * np.exp(1j * self.k * c.real)

    def receive(self, b, c):
        if self.radial:
            return amp(self.k) * np.sum(
                b * jv(-self.m, self.k * abs(c)) * np.exp(1j * self.m * np.angle(c))
            )
        return amp(self.k) * np.exp(1j * self.k * c.real) * np.sum(b * (1j**self.m))

    def baseline(self):
        return complex(self.receive(self.initial / self.wall, self.center))

    def field(self, z):
        z = np.asarray(z, complex)
        if np.any(abs(z - self.center) < self.radius):
            raise ValueError("point inside disk")
        f = jv(0, self.k * abs(z)) if self.radial else np.exp(1j * self.k * z.real)
        return f + _eval(self.k, self.m, z - self.center, self.initial / self.wall)

    def response(self, point, probe_radius, a, check=False):
        """One complex amplitude and optionally held-out interface residuals."""
        z = complex(point)
        k, m = self.k, self.m
        if not (
            0 < a < k * k and probe_radius > 0 and abs(z - self.center) > self.radius + probe_radius
        ):
            raise ValueError("require disjoint bodies and 0 < a < k squared")
        p = k * probe_radius
        b = np.sqrt(k * k - a)
        po = b * probe_radius
        H = hankel1(m, p)
        J = jv(m, p)
        Q = jv(m, po)
        # Avoid cancellation of like-order terms for small probes.
        l = abs(m)
        Jp = jv(l, p)
        Qi = jv(l, po)
        factor = -(b * Jp * jv(l + 1, po) - k * jv(l + 1, p) * Qi) / (
            k * h1vp(l, p) * Qi - b * hankel1(l, p) * jvp(l, po)
        )
        coated = factor * H

        def coupling(center, scale):
            d = m[None, :] - m[:, None]
            return hankel1(d, k * abs(center)) * np.exp(1j * d * np.angle(center)) / scale[None, :]

        ray = z - self.center
        to_probe = coupling(ray, self.wall)
        to_disk = coupling(-ray, H)
        B = self.disk[:, None] * to_disk
        C = coated[:, None] * to_probe
        wave = self.incoming(z)
        yp = np.linalg.solve(np.eye(len(m)) - C @ B, coated * wave + C @ self.initial)
        xd = self.initial + B @ yp
        bd, bc = xd / self.wall, yp / H
        receiver = complex(self.receive(bd, self.center) + self.receive(bc, z))
        if not np.isfinite(receiver):
            raise ArithmeticError("ill-conditioned partial waves")
        if not check:
            return receiver
        incoming = wave + to_probe @ xd
        value = J * incoming + yp
        deriv = k * (jvp(m, p) * incoming + h1vp(m, p) * bc)
        Qp = b * jvp(m, po)
        inner = (Q * value + Qp * deriv) / (Q**2 + Qp**2)
        t = np.arange(227) * 2 * np.pi / 227 + 0.019
        nh = np.exp(1j * t)
        wall = self.center + self.radius * nh
        f = jv(0, k * abs(wall)) if self.radial else np.exp(1j * k * wall.real)
        err = np.max(abs(f + _eval(k, m, wall - self.center, bd) + _eval(k, m, wall - z, bc)))
        wall = z + probe_radius * nh
        f = jv(0, k * abs(wall)) if self.radial else np.exp(1j * k * wall.real)
        ff = (
            -k * jv(1, k * abs(wall)) * (nh.conj() * wall / abs(wall)).real
            if self.radial
            else 1j * k * nh.real * f
        )
        v = f + _eval(k, m, wall - self.center, bd) + _eval(k, m, wall - z, bc)
        gradient = ff + _eval(k, m, wall - self.center, bd, nh) + _eval(k, m, wall - z, bc, nh)
        basis = np.exp(1j * t[:, None] * m)
        return receiver, dict(
            soft=float(err),
            value=float(max(abs(v - basis @ (Q * inner)))),
            flux=float(max(abs(gradient - basis @ (Qp * inner)))),
        )


def _eval(k, m, w, b, normal=None):
    r, phi = abs(w)[..., None], np.angle(w)[..., None]
    H = hankel1(m, k * r)
    if normal is not None:
        vec = normal[..., None] * np.exp(-1j * phi)
        H = k * h1vp(m, k * r) * vec.real + 1j * m / r * H * vec.imag
    return (H * np.exp(1j * m * phi)) @ b
