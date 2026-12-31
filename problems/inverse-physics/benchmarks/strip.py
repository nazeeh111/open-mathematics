"""Independent internal-node DC experiments with a two-terminal strip."""

import json
from pathlib import Path

import numpy as np

from inverse_physics.strip import forward, menu, recover


class Graph:
    """A passive interior with finite unknown contact resistances."""

    def __init__(self, n, rng, step=0.7):
        self.n = n
        self.a = step
        self.m = n + 3
        self.z = rng.uniform(0.35, 1.1, n)
        C = np.triu(rng.uniform(0.05, 2, (self.m, self.m)), 1) / np.sqrt(n)
        C += C.T
        self.L = np.diag(C.sum(axis=0)) - C

    def powers(self, split):
        # Two actual external nodes, positive and grounded, are wired into
        # the interior graph. No baseline map or inverse formulas are used.
        out = []
        for m in menu(self.n, split):
            z = self.z.copy()
            if m:
                z[m[0] : m[1]] += self.a
            mat = np.zeros((self.m + 2, self.m + 2))
            mat[: self.m, : self.m] = self.L
            for j, c in enumerate(1 / z):
                h = self.m + int(j >= split)
                mat[j, j] += c
                mat[h, h] += c
                mat[j, h] = mat[h, j] = -c
            rhs = np.zeros(self.m + 1)
            rhs[-1] = 1.0
            sol = np.linalg.solve(mat[:-1, :-1], rhs)
            out.append(sol[-1])
        return np.array(out)

    def ports(self):
        # Dirichlet data are independently imposed at all n contacts.
        U = np.eye(self.n)
        mat = self.L.copy()
        mat[: self.n, : self.n] += np.diag(1 / self.z)
        B = np.zeros((self.m, self.n))
        B[: self.n] = U / self.z[:, None]
        value = np.linalg.solve(mat, B)
        return (U - value[: self.n]) / self.z[:, None]


def run():
    seed = 127712
    rng = np.random.default_rng(seed)
    rows = []
    for n in (2, 3, 4, 5, 6, 8, 12, 16, 24, 32):
        for split in sorted({1, n // 2, n - 1}):
            g = Graph(n, rng)
            y = g.powers(split)
            truth = g.ports()
            M, j = recover(n, split, g.a, y)
            rel = np.linalg.norm(M - truth) / np.linalg.norm(truth)
            assert rel < 1.0e-8
            assert np.linalg.norm(forward(truth, split, g.a) - y, np.inf) < 1.0e-10
            row = dict(
                n=n,
                split=split,
                scalar_readings=len(y),
                relative_error=float(rel),
                min_abs_current=float(min(abs(j))),
            )
            if n == 8 and split == 4:
                row.update(
                    dict(
                        powers=y.tolist(),
                        truth=truth.tolist(),
                        addition=g.a,
                        masks=menu(n, split),
                        recovered=M.tolist(),
                        currents=j.tolist(),
                    )
                )
            rows.append(row)
        print(n, len(y), max(x["relative_error"] for x in rows), flush=True)
    stress = []
    for n in [6, 12, 24]:
        g = Graph(n, rng)
        truth = g.ports()
        y = g.powers(n // 2)
        for sigma in [1.0e-10, 1.0e-8, 1.0e-6, 1.0e-4, 0.001]:
            err = []
            for _ in range(24):
                noisy = y * (1 + sigma * rng.uniform(-1.0, 1.0, len(y)))
                try:
                    M, j = recover(n, n // 2, g.a, noisy)
                    err.append(float(np.linalg.norm(M - truth) / np.linalg.norm(truth)))
                except (ValueError, np.linalg.LinAlgError):
                    pass
            stress.append(
                dict(
                    n=n,
                    relative_noise=sigma,
                    attempts=24,
                    recovered=len(err),
                    median_error=float(np.median(err)) if err else None,
                    maximum_error=max(err, default=None),
                )
            )
    return dict(seed=seed, addition=0.7, checks=rows, stress=stress)


if __name__ == "__main__":
    result = run()
    Path(__file__).with_suffix(".json").write_text(
        json.dumps(result, indent=2, allow_nan=False) + "\n"
    )
