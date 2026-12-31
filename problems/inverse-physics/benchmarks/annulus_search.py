"""A deliberately falsifiable attempt to remove the external reflector.

Continuation controls a blend of a cylindrical Herglotz wave and a unit plane
wave. Success requires t=1. At every stage check both walls on a distinct grid,
including the omitted scalar flux equation. No finite run certifies equality.
"""

import json
from pathlib import Path

import numpy as np
from scipy.linalg import helmert
from scipy.optimize import brentq
from scipy.special import hankel1, jv


def base(a):
    f = lambda r: (hankel1(1, r) / hankel1(1, a)).imag
    return brentq(f, a + 0.01, a + 5, xtol=1e-14)


def d_j1(z):
    return (jv(0, z) - jv(2, z)) / 2


def fourier_interp(n, theta):
    freqs = np.arange(1, n // 2 + 1)
    grid = 2 * np.pi * np.arange(n) / n
    return (1 + 2 * np.cos((theta[:, None, None] - grid[None, :, None]) * freqs).sum(axis=2)) / n


class Fit:
    def __init__(self, a, degree, phase=0):
        self.a, self.b, self.degree = a, base(a), degree
        self.n = n = 2 * degree + 1
        self.angles = 2 * np.pi * np.arange(n) / n
        self.inner = helmert(n).T
        self.m = 1 + np.arange(-degree, degree + 1)
        self.norm = hankel1(self.m, a)
        self.phase = np.exp(1j * phase)
        self.unit = np.array([2j / (np.pi * r * hankel1(1, r)) for r in (self.a, self.b)])
        self.initial = np.zeros(4 * n - 1)
        self.initial[2 * n - 1 + degree] = -jv(1, a)

    def incident(self, r, theta, t, need_derivative):
        angles = np.exp(1j * theta)
        pos = np.cos(theta)
        plane = self.phase * np.exp(1j * r * pos)
        value = (1 - t) * jv(1, r) * angles + t * plane
        deriv = (1 - t) * d_j1(r) * angles + t * 1j * pos * plane if need_derivative else None
        return value, deriv

    def calculate(self, x, t, test=None):
        n = self.n
        v = self.inner @ x[: n - 1]
        w = x[n - 1 : 2 * n - 1]
        b = (x[2 * n - 1 : 3 * n - 1] + 1j * x[3 * n - 1 :]) / self.norm
        if test is None:
            theta = self.angles
        else:
            theta = test
            basis = fourier_interp(n, theta)
            v, w = basis @ v, basis @ w
        r = np.stack([self.a * np.exp(v), self.b * np.exp(w)])
        angles = np.exp(1j * theta)
        H = hankel1(self.m, r[..., None])
        phase = np.exp(1j * theta[:, None] * self.m)
        field, radial = self.incident(r, theta, t, test is None)
        u = field + (H * phase) @ b
        if test is not None:
            return u, r
        scale = (self.unit[:, None] * angles) ** -1
        z = u * scale
        dh = self.m * H / r[..., None] - hankel1(self.m + 1, r[..., None])
        dr = radial + (dh * phase) @ b
        jac = np.zeros((2, n, len(x)), complex)
        jac[:, :, 2 * n - 1 : 3 * n - 1] = H * phase * scale[..., None] / self.norm
        jac[:, :, 3 * n - 1 :] = 1j * jac[:, :, 2 * n - 1 : 3 * n - 1]
        jac[0, :, : n - 1] = self.inner * (dr[0] * r[0] * scale[0])[:, None]
        jac[1, :, n - 1 : 2 * n - 1] = np.diag(dr[1] * r[1] * scale[1])

        def rows(q):
            return np.concatenate([q[0].real, self.inner.T @ q[0].imag, q[1].real, q[1].imag])

        return rows(z), rows(jac), u

    def guard(self, x):
        n = self.n
        v, w = self.inner @ x[: n - 1], x[n - 1 : 2 * n - 1]
        return (
            np.max(np.abs(np.r_[v, w])) < 1.1
            and np.min(self.b * np.exp(w) - self.a * np.exp(v)) > 0.22
        )

    def solve(self, x, t):
        for _ in range(10):
            err, jac, _ = self.calculate(x, t)
            if np.linalg.norm(err, np.inf) < 3e-12:
                return x
            try:
                move = np.linalg.solve(jac, err)
            except np.linalg.LinAlgError:
                return None
            for f in (0.0, 1.0, 2.0, 3.0, 4.0):
                xn = x - move / (2**f)
                if self.guard(xn) and np.linalg.norm(self.calculate(xn, t)[0]) < np.linalg.norm(
                    err
                ):
                    x = xn
                    break
            else:
                return None
        return None

    def validate(self, x, t):
        solved, jac, on = self.calculate(x, t)
        theta = 2 * np.pi * (np.arange(337) + 0.219) / 337
        u, r = self.calculate(x, t, theta)
        return {
            "plane_fraction": t,
            "equations": float(np.linalg.norm(solved, np.inf)),
            "node_max": float(np.max(abs(on))),
            "withheld_wall_max": float(np.max(abs(u))),
            "minimum_gap_sampled": float(min(r[1] - r[0])),
            "max_radius": float(np.max(r)),
            "jac_condition": float(np.linalg.cond(jac)),
        }

    def follow(self):
        x = self.initial.copy()
        data = [self.validate(x, 0)]
        t, step = 0.0, 0.01
        attempts = 0
        while t < 1 and step > 0.0002 and attempts < 55:
            attempts += 1
            target = min(1.0, t + step)
            trial = self.solve(x, target)
            if trial is None:
                step *= 0.5
                continue
            row = self.validate(trial, target)
            if row["minimum_gap_sampled"] < 0.2:
                step *= 0.5
                continue
            x, t = trial, target
            data.append(row)
            step = min(step * 1.22, 0.12)
        return {
            "inner": self.a,
            "outer": self.b,
            "degree": self.degree,
            "steps": data,
            "attempts": attempts,
            "last_plane_fraction": data[-1]["plane_fraction"],
        }


def run():
    trials = []
    for a in (1.6, 4.7):
        for degree in (4, 7, 11):
            rec = Fit(a, degree).follow()
            trials.append(rec)
            print(a, degree, rec["steps"][-1], flush=True)
    return {
        "interpretation": "Only the pure plane endpoint t=1 is the prescribed experiment. All finite collocation outputs require independent proof.",
        "trials": trials,
    }


if __name__ == "__main__":
    Path(__file__).with_suffix(".json").write_text(json.dumps(run(), indent=2) + "\n")
