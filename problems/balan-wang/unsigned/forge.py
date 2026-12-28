"""Search orthogonal flags by moving their ordered orthonormal basis on O(n).
This is a heuristic proposal generator. No verification calls it."""

from pathlib import Path
import argparse
import itertools
import json
import math
import os
from tempfile import NamedTemporaryFile
import numpy as np
from scipy.optimize import minimize


def dct(n):
    x = np.arange(n) + 0.5
    return np.linalg.qr(np.cos((np.pi / n) * x[:, None] * np.arange(n)))[0]


def groups(n):
    return [
        (r, np.array(list(itertools.combinations(range(n), r)))) for r in range(1, n)
    ]


def scores(u, sets):
    return np.concatenate(
        [np.linalg.svd(u[idx, :r], compute_uv=False)[:, -1] for r, idx in sets]
    )


def improve(initial, sets, limit=160):
    n = len(initial)
    i, j = np.triu_indices(n, 1)
    eye = np.eye(n)

    def state(y):
        h = np.zeros((n, n))
        h[i, j] = y[:-1]
        X = np.linalg.inv(eye - (h - h.T))
        u = initial @ (2 * X - eye)
        return u, X

    cache = {}

    def residual(y):
        if "arg" in cache and np.array_equal(y, cache["arg"]):
            return cache["val"]
        u, X = state(y)
        L = 2 * initial @ X
        c = []
        dc = []
        for r, idx in sets:
            a, s, b = np.linalg.svd(u[idx, :r])
            u1 = (a[:, :, -1][:, None, :] @ L[idx, :])[:, 0, :]
            u2 = b[:, -1] @ X[:, :r].T
            c.extend(s[:, -1])
            dc.append(u1[:, i] * u2[:, j] - u1[:, j] * u2[:, i])
        a = np.array(c) - y[-1]
        d = np.column_stack((np.vstack(dc), -np.ones(len(a))))
        cache.update(arg=y.copy(), val=(a, d))
        return a, d

    x = np.zeros(len(i) + 1)
    x[-1] = min(scores(initial, sets)) * 0.97
    best = [x[-1], initial]

    def track(y):
        a = float(residual(y)[0].min() + y[-1])
        if a > best[0]:
            best[:] = a, state(y)[0]

    g = np.zeros_like(x)
    g[-1] = -1.0
    sol = minimize(
        lambda y: -y[-1],
        x,
        method="SLSQP",
        jac=lambda y: g,
        constraints=[
            dict(
                type="ineq", fun=lambda y: residual(y)[0], jac=lambda y: residual(y)[1]
            )
        ],
        callback=track,
        options=dict(maxiter=limit, ftol=5e-12),
    )
    track(sol.x)
    return best[1], sol.success, sol.nit


def save(path, data):
    """Publish a complete checkpoint. A concurrent run may have filled it."""
    with NamedTemporaryFile(
        dir=path.parent, suffix=".part", mode="w", delete=False
    ) as out:
        tmp = Path(out.name)
        try:
            json.dump(data, out, separators=(",", ":"), allow_nan=False)
            out.write("\n")
            out.flush()
            try:
                os.link(tmp, path)
            except FileExistsError:
                if path.read_bytes() != tmp.read_bytes():
                    raise ValueError(f"conflicting result at {path}") from None
        finally:
            tmp.unlink()


def real(value):
    return type(value) in (int, float) and math.isfinite(value)


def validate(rec, cfg, initial, sets):
    if (
        type(rec) is not dict
        or set(rec) != {"options", "input", "score", "u", "success", "steps"}
        or type(rec["options"]) is not dict
        or rec["options"] != cfg
        or not all(type(x) is int for x in rec["options"].values())
        or type(rec["steps"]) is not int
        or not 0 <= rec["steps"] <= cfg["limit"] + 1
        or type(rec["success"]) is not bool
    ):
        raise ValueError("checkpoint settings or status")
    n = cfg["n"]
    rows = rec["u"]
    if (
        type(rows) is not list
        or len(rows) != n
        or not all(
            type(row) is list
            and len(row) == n
            and all(real(x) and abs(x) <= 1 + 1e-9 for x in row)
            for row in rows
        )
    ):
        raise ValueError("expected an n by n real array")
    u = np.array(rows, dtype=float)
    if np.linalg.norm(u.T @ u - np.eye(n)) > 1e-9:
        raise ValueError("orthogonality check")
    score = float(min(scores(u, sets)))
    for key, value in (("input", float(min(scores(initial, sets)))), ("score", score)):
        if not real(rec[key]) or abs(value - rec[key]) > 1e-9:
            raise ValueError(f"checkpoint {key} value")
    return score, u


def loop(dest, n, start, stop, seed, limit, export=None):
    if not all(type(x) is int for x in (n, start, stop, seed, limit)) or not (
        n >= 2 and seed >= 0 and 0 <= start < stop and limit > 0
    ):
        raise ValueError("use n >= 2, seed >= 0, 0 <= start < stop, limit > 0")
    sets = groups(n)
    d = dest / str(n)
    d.mkdir(exist_ok=True, parents=True)
    best, chosen, step_id = -1.0, None, None
    for step in range(start, stop):
        path = d / (f"case-{step:05d}.json")
        cfg = dict(n=n, step=step, seed=seed, limit=limit)
        rng = np.random.default_rng([seed, n, step])
        X = dct(n) if step == 0 else np.linalg.qr(rng.normal(size=(n, n)))[0]
        existing = path.exists()
        if existing:
            rec = json.loads(path.read_bytes())
        else:
            u, success, steps = improve(X, sets, limit)
            rec = dict(
                options=cfg,
                input=float(min(scores(X, sets))),
                score=float(min(scores(u, sets))),
                success=bool(success),
                steps=int(steps),
                u=u.tolist(),
            )
        s, u = validate(rec, cfg, X, sets)
        if not existing:
            save(path, rec)
        if s > best:
            best, chosen, step_id = s, u, step
            print(n, step, f"{s:.13g}", rec["steps"], rec["success"], flush=True)
    print("done", n, stop - start, "best step", step_id, flush=True)
    if export is not None:
        # Always certify the rounded columns again. These are not the
        # floating-point iterates used for ranking the proposals.
        import blocks
        import audit
        from lift import write_once

        rows = [[round(10**13 * float(x)) for x in row] for row in chosen]
        record = blocks.bracket(rows, "flag")
        count = blocks.verify(record)
        if audit.audit(record) != count:
            raise ValueError("block count disagreement")
        path = export / f"n{n}.json"
        write_once(path, record)
        print(
            path, count, "blocks, strict lower bound", record["lo"], "/", record["den"]
        )
    return step_id


if __name__ == "__main__":
    pa = argparse.ArgumentParser(description=__doc__)
    pa.add_argument("n", nargs="+", type=int)
    pa.add_argument("--dir", type=Path, required=True)
    pa.add_argument("--seed", type=int, default=12370004)
    pa.add_argument("--limit", type=int, default=160)
    pa.add_argument("--start", type=int, default=0)
    pa.add_argument("--stop", type=int, default=25)
    pa.add_argument(
        "--export", type=Path, help="certify each winner and write nN.json here"
    )
    a = pa.parse_args()
    for n in a.n:
        loop(a.dir, n, a.start, a.stop, a.seed, a.limit, a.export)
