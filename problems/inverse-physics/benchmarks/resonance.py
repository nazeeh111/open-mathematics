"""Search for nested even walls from two different angular resonances.

Start with a standing cylindrical superposition. At t=1 the input is exactly
the specified plane wave. We use Galerkin residuals on oversampled walls,
a rank-truncated SVD corrector and an independent validation grid. Null
residuals of finitely many moments cannot prove the PDE identity.
"""

import json
from pathlib import Path

import numpy as np
from scipy.optimize import brentq
from scipy.special import hankel1, jv

BRACKETS = {3: (0.1, 0.6), 4: (1, 1.6), 5: (2.3, 2.9), 6: (3.4, 4.0), 7: (4.5, 5.2)}


def seed(m):
    def outer(a):
        def test(r):
            return (hankel1(0, r) / hankel1(0, a)).imag

        return brentq(test, a + 5.0, a + 7.0)

    def f(a):
        return (hankel1(m, outer(a)) / hankel1(m, a)).imag

    a = brentq(f, *BRACKETS[m])
    return np.array([a, outer(a)])


class Pair:
    def __init__(self, m, degree, offset=0):
        self.ab = seed(m)
        self.m = m
        self.freq = l = np.arange(degree + 1)
        self.n = n = len(l)
        self.offset = offset
        self.norm = hankel1(l, self.ab[0])
        # The initial density equals the incident plane wave in modes 0,m.
        self.weights = np.zeros(n, dtype=complex)
        self.weights[0] = 1.0
        self.weights[m] = 2 * 1j**m
        b = -self.weights * jv(l, self.ab[0])
        self.initial = np.r_[np.zeros(2 * n), b.real, b.imag]
        self.training = self.basis(3 * n, 0.5)
        self.testing = self.basis(271, 0.37)
        self.scales = np.r_[
            np.full(n, 0.28 / self.ab[0]), np.full(n, 0.28 / self.ab[1]), np.ones(2 * n)
        ]

    def basis(self, n, s):
        ang = np.pi * (np.arange(n) + s) / n
        return (np.cos(ang), np.cos(ang[:, None] * self.freq))

    def equations(self, x, t, mode="correct"):
        n = self.n
        ct, basis = self.testing if mode == "validate" else self.training
        v = x[: 2 * n].reshape(2, n) @ basis.T
        if np.max(abs(v)) > 0.9:
            return None
        r = self.ab[:, None] * np.exp(v)
        if np.min(r[1] - r[0]) < 0.8:
            return None
        l = self.freq
        H = hankel1(l, r[..., None])
        b = (x[2 * n : 3 * n] + 1j * x[3 * n :]) / self.norm
        plane = np.exp(1j * r * ct)
        I = jv(0, r) + self.weights[self.m] * jv(self.m, r) * basis[:, self.m]
        value = (1 - t) * I + t * plane + (H * b * basis).sum(axis=-1)
        if mode == "validate":
            return dict(
                held_max=float(np.max(abs(value))),
                held_rms=float(np.sqrt(np.mean(abs(value) ** 2))),
                min_radius=float(np.min(r[0])),
                max_radius=float(np.max(r[1])),
                wall_gap=float(np.min(r[1] - r[0])),
            )
        project = basis.T / len(ct)
        moments = (value @ project.T).ravel()
        residual = np.r_[moments.real, moments.imag]
        if mode != "correct":
            return residual
        dI = (
            -jv(1, r)
            + self.weights[self.m]
            * (jv(self.m - 1, r) - self.m / r * jv(self.m, r))
            * basis[:, self.m]
        )
        radial = (
            (1 - t) * dI
            + 1j * t * ct * plane
            + (((l / r[..., None]) * H - hankel1(l + 1, r[..., None])) * b * basis).sum(axis=-1)
        )
        A = project @ ((r * radial)[..., None] * basis)
        C = project @ (H / self.norm * basis)
        zero = np.zeros_like(A[0])
        jac = np.block([[A[0], zero, C[0], 1j * C[0]], [zero, A[1], C[1], 1j * C[1]]])
        return residual, np.vstack([jac.real, jac.imag]) * self.scales

    def solve(self, x, t):
        for _ in range(10):
            eq, jac = self.equations(x, t)
            u, s, vh = np.linalg.svd(jac, full_matrices=False)
            remaining = u[:, :-1].T @ eq
            err = np.linalg.norm(remaining)
            if err < 2.0e-12:
                return x, dict(
                    t=float(t),
                    projected=float(err),
                    omitted=float(abs(u[:, -1] @ eq)),
                    condition=float(s[0] / s[-2]),
                    **self.equations(x, t, "validate"),
                )
            move = self.scales * (vh[:-1].T @ (remaining / s[:-1]))
            for i in range(7):
                y = x - move * (0.5**i)
                test = self.equations(y, t, "trial")
                if test is not None and np.linalg.norm(u[:, :-1].T @ test) < err:
                    x = y
                    break
            else:
                return None
        return None

    def run(self):
        x, s0 = self.solve(self.initial.copy(), 0.0)
        rows = [s0]
        t, step, attempt = 0.0, 0.01, 0
        while t < 1.0 and step > 2e-5 and attempt < 32:
            attempt += 1
            target = min(1.0, t + step)
            result = self.solve(x, target)
            if result is None or result[1]["held_max"] > 0.03:
                step /= 2
                continue
            x, rec = result
            rows.append(rec)
            t = target
            step = min(0.09, step * 1.4)
        return dict(
            m=self.m,
            degree=self.n - 1,
            seed=self.ab.tolist(),
            attempts=attempt,
            steps=rows,
            last_t=t,
            plane_endpoint=bool(t == 1.0),
        )


def run():
    rows = []
    for m, n in [(3, 9), (4, 10), (5, 11), (6, 12), (7, 13), (4, 16), (6, 18)]:
        result = Pair(m, n).run()
        rows.append(result)
        print(m, n, result["steps"][-1], flush=True)
    return dict(
        description="Only a continued t=1 would test plane-wave incidence. A sampled residual alone proves no identity.",
        trials=rows,
    )


if __name__ == "__main__":
    Path(__file__).with_suffix(".json").write_text(
        json.dumps(run(), indent=2, allow_nan=False) + "\n"
    )
