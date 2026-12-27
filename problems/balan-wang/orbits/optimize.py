"""Compute candidate projective optimal metrics. All acceptance tests are separate."""

import argparse
import json
import math
from itertools import combinations
from pathlib import Path

import numpy as np
import verify
from scipy.optimize import least_squares, minimize, nnls


def charts(rows):
    n = len(rows)
    m = len(rows[0])
    if (
        m < 2
        or n <= m
        or not all(
            type(r) is list and len(r) == m and all(type(x) is int for x in r)
            for r in rows
        )
    ):
        raise ValueError("expected n > m integer row vectors")
    prev = {0: 1}
    for k in range(1, m + 1):
        layer = {}
        for ids in combinations(range(n), k):
            mask = sum(1 << i for i in ids)
            v = 0
            for i in ids:
                v = rows[i][k - 1] * prev[mask ^ (1 << i)] - v
            layer[mask] = v
        prev = layer
    if not all(prev.values()):
        raise ValueError("zero maximal minor")
    neg = {z: v < 0 for z, v in prev.items()}
    keep = []
    for mask, ids in zip(prev, combinations(range(n), m), strict=True):
        want = None
        for j in range(n):
            if (mask >> j) & 1:
                continue
            pat = 0
            for k, i in enumerate(ids):
                # j crosses precisely the other selected indices between i and j.
                flips = k - ((mask & ((1 << j) - 1)).bit_count() - (int(i < j)))
                pat = pat * 2 + ((neg[mask ^ (1 << i) ^ (1 << j)] + flips) & 1)
            if pat & 1:
                pat ^= (1 << m) - 1
            if want is None:
                want = pat
            elif want != pat:
                break
        else:
            keep.append(ids)
    return np.array(keep, int)


def coordinates(m):
    z = []
    for i in range(1, m):
        p = np.zeros((m, m))
        p[np.arange(i), np.arange(i)] = 1
        p[i, i] = -i
        z.append(p / np.sqrt(i * (i + 1)))
        for j in range(i):
            p = np.zeros((m, m))
            p[i, j] = p[j, i] = 1 / np.sqrt(2.0)
            z.append(p)
    return np.array(z)


def normrows(A):
    return A / np.linalg.norm(A, axis=1)[:, None]


def profile(X, B):
    Y = X[B]
    left, s, right = np.linalg.svd(Y, full_matrices=False)
    u, v = right[:, -1, :], left[:, :, -1]
    V = Y * v[:, :, None]
    r = u[:, :, None] * u[:, None, :] - V.transpose(0, 2, 1) @ V
    return np.log(s[:, -1]), r, u, v


def solve_trust(X, edges, E, z0):
    m = X.shape[1]
    eye = np.eye(m)
    flat = E.reshape(len(E), -1)

    def gap(p):
        h = eye + np.einsum("k,kij->ij", p[:-1], E)
        logs, r, _, _ = profile(normrows(X @ h), edges)
        grad = (np.linalg.inv(h) @ r).reshape(len(edges), -1) @ flat.T
        return logs - p[-1], np.column_stack((grad, -np.ones(len(edges))))

    def ball(p):
        return 0.49 - p[:-1] @ p[:-1]

    def grad(p):
        return np.r_[-2 * p[:-1], 0.0]

    g = np.r_[np.zeros(len(E)), -1.0]
    result = minimize(
        lambda p: -p[-1],
        np.r_[np.zeros(len(E)), z0],
        jac=lambda p: g,
        method="SLSQP",
        bounds=[(-0.69, 0.69)] * len(E) + [(z0 - 1.0, 0.0)],
        constraints=[
            {"type": "ineq", "fun": lambda p: gap(p)[0], "jac": lambda p: gap(p)[1]},
            {"type": "ineq", "fun": ball, "jac": grad},
        ],
        options={"ftol": 1e-12, "maxiter": 150},
    )
    return result.x, eye + np.einsum("k,kij->ij", result.x[:-1], E), result


def weights(r, E):
    return nnls(
        np.vstack(
            ((r.reshape(len(r), -1) @ E.reshape(len(E), -1).T).T, np.ones(len(r)))
        ),
        np.r_[np.zeros(len(E)), 1.0],
    )[0]


def polish(X, B, E, q):
    m = X.shape[1]
    eye = np.eye(m)

    def residual(p, details=False):
        H = eye + np.einsum("k,kij->ij", p[: len(E)], E)
        logs, r, u, v = profile(normrows(X @ H), B)
        if details:
            return H, logs, r, u, v
        return np.r_[
            logs - p[-1],
            E.reshape(len(E), -1) @ (p[len(E) : -1] @ r.reshape(len(B), -1)),
            p[len(E) : -1].sum() - 1.0,
        ]

    p = np.r_[np.zeros(len(E)), q, profile(X, B)[0].min()]
    t = least_squares(
        residual, p, method="lm", ftol=1e-14, gtol=1e-14, xtol=1e-14, max_nfev=10
    )
    return t.x[len(E) : -1], residual(t.x, True)


def optimum(rows, log=False):
    A = normrows(np.asarray(rows, float))
    n, m = A.shape
    G = np.eye(m)
    E = coordinates(m)
    B = charts(rows)
    X = A
    dump = print if log else lambda *a, **k: None
    val = profile(A, B)[0]
    start = np.exp(val.min())
    dump("begin", len(B), start, flush=True)
    for k in range(35):
        old = val.min()
        chosen = list(np.argsort(val)[: 3 * len(E) + 2])
        for j in range(12):
            p, H, raw = solve_trust(X, B[chosen], E, old)
            trial = normrows(X @ H)
            val = profile(trial, B)[0]
            if val.min() >= p[-1] - 2e-8:
                break
            add = [
                i
                for i in np.argsort(val)[: len(E)]
                if i not in chosen and val[i] < p[-1] - 1e-8
            ]
            if not add:
                break
            chosen.extend(add)
        dump(
            "step",
            k,
            j,
            np.exp(val.min()),
            p[-1] - val.min(),
            np.linalg.norm(p[:-1]),
            raw.success,
            flush=True,
        )
        if val.min() < old - 1e-10:
            break
        G = G @ H
        X = normrows(A @ G)
        if val.min() < old + 1e-10 or np.linalg.norm(p[:-1]) < 1e-5:
            break
    val = profile(X, B)[0]
    I = np.flatnonzero(val < val.min() + 2e-7)
    logs, r, u, v = profile(X, B[I])
    q = weights(r, E)
    ix = q > 1e-10
    F = B[I[ix]]
    oldG = G
    oldq = q[ix]
    oldu = u[ix]
    G0 = X
    q, S = polish(X, F, E, oldq)
    H, logs, r, u, v = S
    G = G @ H
    X = normrows(A @ G)
    P = (u.T * q) @ u
    w = np.bincount(F.ravel(), (v**2 * q[:, None]).ravel(), minlength=n)
    W = (X.T * w) @ X
    val = profile(X, B)[0]
    dump(
        "end",
        m,
        len(B),
        len(I),
        len(F),
        start,
        np.exp(val.min()),
        "ratio",
        np.exp(val.min()) / start,
        "pmin",
        q.min(),
        "eig",
        np.linalg.eigvalsh(P)[0],
        "KKT",
        np.linalg.norm(P - W),
        "gap",
        logs.max() - val.min(),
        flush=True,
    )
    chosen = (oldG, oldq, F, oldu)
    if q.min() > 0 and val.min() >= profile(G0, B)[0].min() - 5e-13:
        chosen = (G, q, F, u)
    else:
        dump("discarding final step, retaining prior contacts", flush=True)
    return B, chosen


def integers(vals, d=10**15):
    return [[round(float(x) * d) for x in r] for r in vals]


def bracket(A, B, d):
    Y = normrows(np.asarray(A, float))
    small = np.linalg.svd(Y[B], compute_uv=False)[:, -1]
    k = small.argmin()
    v = small[k]
    lo = math.floor(d * v)
    hi = lo + 1
    witness = B[k].tolist()
    for backoff in (0, 1, 4, 16, 64, 256, 1024, 4096, 16384, 65536):
        trial = [max(lo - backoff, 1), hi + backoff, witness]
        try:
            verify.direct_score(
                verify.certificate(A, {"test": trial, "den": d}, "test")
            )
            return trial
        except ValueError:
            if trial[0] == 1:
                raise
    raise ArithmeticError(
        "failed to enclose a score, check the conditioning or decrease the mesh precision"
    )


def solve(rows, places=12, verbose=False):
    if not 5 <= places <= 15:
        raise ValueError("expected 5 to 15 digits")
    verify.need(
        type(rows) is list
        and len(rows) >= 3
        and all(verify.vector(v, (len(rows) + 1) // 2) for v in rows)
        and len(rows) % 2 == 1,
        "expected 2m-1 integer directions of length m",
    )
    d = 10**places
    B, (G, q, F, U) = optimum(rows, verbose)
    Gz = integers(G / np.max(abs(G)))
    C = verify.multiply(rows, Gz)
    before = bracket(rows, B, d)
    after = bracket(C, B, d)
    contacts = [
        [I, max(1, round(x * 10**17)), v]
        for I, x, v in zip(F.tolist(), q, integers(U), strict=True)
    ]
    data = verify.ingredients(C, contacts)
    floor = max(before[0], after[0])
    hi = floor + 1
    while not verify.upper(data, hi, d):
        hi = floor + 2 * (hi - floor)
        if hi > 4 * d:
            raise ArithmeticError("candidate upper bound inconclusive")
    while hi - floor > 1:
        mid = (hi + floor) // 2
        if verify.upper(data, mid, d):
            hi = mid
        else:
            floor = mid
    proof = {
        "format": "bw-orbit-v1",
        "rows": rows,
        "map": Gz,
        "den": d,
        "before": before,
        "after": after,
        "contacts": contacts,
        "upper": hi,
    }
    verify.verify(proof)
    return proof


def run(path, rows, places, verbose=False):
    if path.exists():
        r = verify.read(path)
        verify.need(
            json.dumps(r["rows"]) == json.dumps(rows) and r["den"] == 10**places,
            "existing certificate for different input or precision",
        )
    else:
        r = solve(rows, places, verbose)
        path.parent.mkdir(exist_ok=True, parents=True)
        with path.open("x") as f:
            f.write(json.dumps(r, separators=(", ", ": ")) + "\n")
    print(path, verify.verify(verify.read(path)), flush=True)
    return r


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("source", type=Path)
    p.add_argument("output", type=Path)
    p.add_argument("--places", type=int, default=12)
    p.add_argument("--verbose", action="store_true")
    args = p.parse_args()
    run(args.output, verify.read(args.source)["rows"], args.places, args.verbose)
