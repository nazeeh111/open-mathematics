"""Optimize the worst Parseval score over all positive row scalings, then certify."""

import argparse
import json
from math import floor, isqrt
from pathlib import Path

import numpy as np
import scale_cert as check
from optimize import charts, integers
from scipy.optimize import least_squares, minimize, nnls


def state(B, C, Z, s):
    n = len(s)
    z = np.exp(s[C][:, :, None] - s[B][:, None, :]) * Z
    u, t, v = np.linalg.svd(z, full_matrices=False)
    g = np.zeros((len(z), n))
    ids = np.arange(len(z))[:, None]
    g[ids, C] = u[:, :, 0] ** 2
    g[ids, B] = -(v[:, 0, :] ** 2)
    return np.log(t[:, 0]), g, v[:, 0, :]


def minimize_max(B, C, Z, n):
    def eval_at(s):
        return state(B, C, Z, s)

    vals = eval_at(np.zeros(n))[0]
    active = list(np.argsort(-vals)[: 3 * n])
    z = np.r_[np.zeros(n), vals.max()]
    objective = np.r_[np.zeros(n), 1.0]
    constraint = np.r_[np.ones(n), 0.0]
    for _ in range(40):
        I = np.array(active)

        def slack(p, I=I):
            l, g, _ = state(B[I], C[I], Z[I], p[:-1])
            return p[-1] - l, np.column_stack((-g, np.ones(len(g))))

        res = minimize(
            lambda p: p[-1],
            z,
            jac=lambda p: objective,
            method="SLSQP",
            constraints=[
                {
                    "type": "eq",
                    "fun": lambda p: p[:-1].sum(),
                    "jac": lambda p: constraint,
                },
                {
                    "type": "ineq",
                    "fun": lambda p: slack(p)[0],
                    "jac": lambda p: slack(p)[1],
                },
            ],
            bounds=[(-45, 45)] * n + [(0, vals.max() + 1)],
            options={"ftol": 1.0e-12, "maxiter": 250},
        )
        z = res.x
        f, g, _ = eval_at(z[:-1])
        add = [
            i for i in np.argsort(-f)[:n] if i not in active and f[i] > z[-1] + 1e-10
        ]
        if not add:
            break
        active.extend(add)
        z[-1] = f.max()
    I = np.flatnonzero(f >= f.max() - 1e-7)
    weights = nnls(np.vstack([g[I].T, np.ones(len(I))]), np.r_[np.zeros(n), 1.0])[0]
    I = I[weights > 1e-12]
    weights = weights[weights > 1e-12]
    if not len(weights):
        raise ArithmeticError("no contacts")

    def residual(p):
        l, g, _ = state(B[I], C[I], Z[I], p[:n])
        q = p[n:-1]
        return np.r_[l - p[-1], (q @ g)[:-1], q.sum() - 1, p[:n].sum()]

    sol = least_squares(
        residual,
        np.r_[z[:-1], weights, f.max()],
        method="lm",
        ftol=1e-14,
        gtol=1e-14,
        xtol=1e-14,
        max_nfev=20,
    ).x
    chosen = sol[n:-1]
    s = sol[:n]
    if chosen.min() <= 0 or eval_at(s)[0].max() > f.max() + 1e-11:
        s, chosen = z[:-1], weights
    values, _, vectors = eval_at(s)
    return s, I, chosen, vectors[I], values.max()


def solve(rows, places=12):
    if not 5 <= places <= 15:
        raise ValueError("precision")
    n, _m, _ = check.data(rows)
    B = charts(rows)
    C = np.array([sorted(set(range(n)) - set(b)) for b in B])
    raw = np.asarray(rows, float)
    norm = np.linalg.norm(raw, axis=1)
    A = raw / norm[:, None]
    Z = A[C] @ np.linalg.inv(A[B])
    s, I, q, v, logr = minimize_max(B, C, Z, n)
    raw_weights = np.exp(2 * s) / (norm**2)
    ratio = raw_weights / raw_weights.max()
    w = [round(float(t) * 10**40) for t in ratio]
    if not all(w):
        raise ArithmeticError("scaling needs more precision")
    # Use the optimizing singular vectors as probes in original coordinates.
    x = np.linalg.solve(A[B[I]], (v * np.exp(-s[B[I]]))[:, :, None])[:, :, 0]
    x /= np.max(abs(x))
    contacts = [
        [J, max(1, round(float(a) * 10**18)), y]
        for J, a, y in zip(B[I].tolist(), q, integers(x, 10**18), strict=True)
    ]
    den = 10**places
    lo = floor(den / np.sqrt(1 + np.exp(2 * logr)))
    total, partial = check.dual(rows, contacts)
    hi = 1 + max(isqrt(den * den * p // t) for p, t in zip(partial, total, strict=True))
    rec = {
        "format": "bw-scale-v1",
        "rows": rows,
        "weights": w,
        "den": den,
        "lo": min(lo, hi - 1),
        "hi": hi,
        "contacts": contacts,
    }
    candidate = rec["lo"]
    for back in [0, 1, 4, 16, 64, 256, 1024, 4096, 16384, 65536]:
        rec["lo"] = candidate - back
        if rec["lo"] <= 0:
            break
        try:
            check.verify(rec)
            return rec
        except ValueError as e:
            if not str(e).startswith(("absolute test", "signed test")):
                raise
    raise ArithmeticError("unable to certify a lower bound")


def run(rows, places, path):
    if path.exists():
        rec = check.read(path)
        check.need(
            json.dumps(rec["rows"]) == json.dumps(rows) and rec["den"] == 10**places,
            "source or precision mismatch",
        )
    else:
        rec = solve(rows, places)
        path.parent.mkdir(exist_ok=True, parents=True)
        with path.open("x") as fp:
            fp.write(json.dumps(rec, separators=(", ", ": ")) + "\n")
    print(path, check.verify(check.read(path)), flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("sources", type=Path, nargs="+")
    p.add_argument("--output", type=Path, required=True)
    p.add_argument("--places", type=int, default=12)
    a = p.parse_args()
    for src in a.sources:
        run(check.read(src)["rows"], a.places, a.output / src.name)
