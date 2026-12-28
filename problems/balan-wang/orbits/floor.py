"""Generate and certify a design constrained by a full-frame lower bound."""

import argparse
import json
from fractions import Fraction
from pathlib import Path

import floor_cert
import numpy as np
import optimize as op
import verify
from balance import scale_rows
from scipy.optimize import least_squares, minimize


def tightbase(A):
    n, m = A.shape
    X = scale_rows(A)
    Z = (
        (np.eye(m)[None, :, :] - X[:, :, None] * X[:, None, :])[:, :, :, None]
        * A[:, None, None, :]
    ).reshape(n * m, -1)
    G = np.linalg.svd(Z, full_matrices=False)[2][-1].reshape(m, m).T
    Y = op.normrows(A @ G)
    if np.linalg.norm(Y.T @ Y - (n / m) * np.eye(m)) > 1e-8:
        raise ArithmeticError("tight base")
    return G


def symbasis(m):
    F = np.zeros((m * (m + 1) // 2, m, m))
    for j, (a, b) in enumerate(zip(*np.tril_indices(m))):
        F[j, a, b] = F[j, b, a] = 1.0
    return F


def act(X, B, lo, verbose):
    n, m = X.shape
    b = n / m - lo
    E = op.coordinates(m)
    flat = E.reshape(len(E), -1)
    I = np.eye(m)
    idx = np.tril_indices(m)
    L = np.eye(m * m).reshape(-1, m, m)

    def maps(p):
        g = I + np.einsum("i,ijk->jk", p[: len(E)], E)
        l = np.einsum("i,ijk->jk", p[len(E) : -1], L)
        return g, l

    def profile(p):
        g, l = maps(p)
        y = op.normrows(X @ g)
        H = np.linalg.inv(g) @ E
        d = y @ H
        d -= np.einsum("dij,ij->di", d, y)[:, :, None] * y
        r = (y.T @ y - lo * I) / b - l @ l.T
        q = y.T @ d / b
        m1 = q + q.transpose(0, 2, 1)
        q = -L @ l.T
        m2 = q + q.transpose(0, 2, 1)
        J = np.concatenate((m1, m2, np.zeros((1, m, m))), axis=0)
        return r[idx], J[:, *idx].T

    logs = op.profile(X, B)[0]
    chosen = list(np.argsort(logs)[: 3 * len(E) + 1])
    p0 = np.r_[np.zeros(len(E)), I.ravel(), logs.min()]
    for _ in range(20):
        ix = B[chosen]

        def values(p, ix=ix):
            g, _l = maps(p)
            logs, r, _, _ = op.profile(op.normrows(X @ g), ix)
            grad = (np.linalg.inv(g) @ r).reshape(len(ix), -1) @ flat.T
            return logs - p[-1], np.column_stack(
                (grad, np.zeros((len(ix), len(L))), -np.ones(len(ix)))
            )

        obj = np.zeros(len(p0))
        obj[-1] = -1.0
        result = minimize(
            lambda p: -p[-1],
            p0,
            jac=lambda p, obj=obj: obj,
            method="SLSQP",
            bounds=[(-4.0, 4.0)] * (len(p0) - 1) + [(p0[-1] - 4.0, 0.0)],
            constraints=[
                {
                    "type": "ineq",
                    "fun": lambda p: values(p)[0],
                    "jac": lambda p: values(p)[1],
                },
                {
                    "type": "eq",
                    "fun": lambda p: profile(p)[0],
                    "jac": lambda p: profile(p)[1],
                },
            ],
            options={"ftol": 2e-12, "maxiter": 250},
        )
        p = result.x
        g, _ = maps(p)
        Z = op.normrows(X @ g)
        logs = op.profile(Z, B)[0]
        err = np.linalg.norm(profile(p)[0])
        if verbose:
            print(
                "step",
                result.nit,
                result.success,
                np.exp(logs.min()),
                p[-1] - logs.min(),
                err,
                np.linalg.eigvalsh(Z.T @ Z) - lo,
                flush=True,
            )
        if logs.min() >= p[-1] - 1e-7:
            break
        add = [
            i
            for i in np.argsort(logs)[: len(E)]
            if i not in chosen and logs[i] < p[-1] - 1e-8
        ]
        if not add:
            break
        chosen.extend(add)
        p0 = p
    return g


def refine(Z, lo, B, verbose):
    _n, m = Z.shape
    E = op.coordinates(m)
    I = np.eye(m)
    V = E.reshape(len(E), -1)
    logs = op.profile(Z, B)[0]
    active = B[logs < logs.min() + 2e-7]
    lam, Q = np.linalg.eigh(Z.T @ Z - lo * I)
    U = Q[:, lam < 1e-4]
    F = Q[:, lam >= 1e-4]
    r = U.shape[1]
    M = symbasis(r)
    ind = np.tril_indices(r)

    def maps(p):
        h = I + np.einsum("i,ijk->jk", p[: len(E)], E)
        y = op.normrows(Z @ h)
        A = y.T @ y - lo * I
        K = U - F @ np.linalg.solve(F.T @ A @ F, F.T @ A @ U)
        full = K @ M @ K.T
        w = np.einsum("fij,ij->fi", y @ full, y) / lo
        bars = full - y.T @ (w[:, :, None] * y)
        L, t, u, v = op.profile(y, active)
        D = np.concatenate((t, bars), axis=0)
        dual = np.vstack(
            (V @ D.reshape(len(D), -1).T, np.r_[np.ones(len(L)), np.zeros(len(M))])
        )
        return h, y, dual, K, L, u, v, (U.T @ A @ K)[ind]

    p0 = np.zeros(len(E) + len(active) + len(M) + 1)
    vec = np.r_[np.zeros(len(E)), 1.0]
    d = maps(p0)[2]
    p0[len(E) : -1] = np.linalg.lstsq(d, vec, rcond=1.0e-8)[0]
    p0[-1] = logs.min()

    def f(p):
        _, _, d, _K, L, _, _, ev = maps(p)
        return np.r_[d @ p[len(E) : -1] - vec, L - p[-1], ev]

    if verbose:
        print(
            "proto",
            np.linalg.norm(f(p0)),
            p0[len(E) : len(E) + len(active)].min(),
            flush=True,
        )
    sol = least_squares(
        f, p0, method="lm", ftol=1e-14, gtol=1e-14, xtol=1e-14, max_nfev=14
    )
    p = p0 if np.linalg.norm(f(p0)) < 3.0e-8 else sol.x
    h, y, d, K, _L, u, _v, _ev = maps(p)
    masses = p[len(E) : len(E) + len(active)]
    A = K @ np.einsum("k,kij->ij", p[len(E) + len(active) : -1], M) @ K.T
    if verbose:
        print(
            "refined",
            len(active),
            r,
            np.exp(p[-1]),
            np.linalg.norm(f(p)),
            masses,
            np.linalg.eigvalsh(A),
            op.profile(y, B)[0].min() - p[-1],
            flush=True,
        )
    return h, active, masses, u, A


def candidates(rows, target, verbose=False):
    A = op.normrows(np.asarray(rows, float))
    _n, _m = A.shape
    G = tightbase(A)
    X = op.normrows(A @ G)
    B = op.charts(rows)
    H = act(X, B, target, verbose)
    H2, active, masses, u, M = refine(op.normrows(X @ H), target, B, verbose)
    return A, B, G, H @ H2, active, masses, u, M


def directions(H):
    return op.integers(H / np.max(abs(H)), 10**16)


def solve(rows, ratio=Fraction(9, 10), places=12, verbose=False, offset=1.0e-7):
    verify.need(type(rows) is list and rows and type(rows[0]) is list, "array")
    n, m = len(rows), len(rows[0])
    verify.need(
        n == 2 * m - 1 and m >= 2 and all(verify.vector(row, m) for row in rows),
        "directions",
    )
    verify.need(5 <= places <= 15, "places")
    bound = Fraction(ratio) * n / m
    a = [bound.numerator, bound.denominator]
    target = float(bound) - offset
    verify.need(0 < ratio < 1 and 0 < offset < float(bound), "floor")
    d = 10**places
    A, B, G, H, active, p, u, M = candidates(rows, target, verbose)
    dual = directions(G @ H)
    # Move the metric back towards the tight one until strict primal feasibility.
    D = np.linalg.inv(H @ H.T)
    rho = np.linalg.eigvalsh(D)[-1]
    delta = offset * rho / (n / m - float(bound))
    for step in range(12):
        z, w = np.linalg.eigh(D + delta * (1.0001 * 2**step) * np.eye(m))
        primal = directions(G @ ((w * z ** (-0.5)) @ w.T))
        X = verify.multiply(rows, primal)
        if floor_cert.lower(X, a):
            break
    else:
        raise ArithmeticError("unable to certify a primal frame bound")
    after = op.bracket(X, B, d)
    Y = op.normrows(A @ G @ H)
    sig = np.exp(op.profile(Y, active)[0])
    verify.need(np.min(p) > 0, "negative contact mass")

    def triple(block, weight, x):
        return [
            block,
            max(1, round(float(weight) * 10**24)),
            op.integers([x], 10**16)[0],
        ]

    contacts = [
        triple(I, w / (t * t), x)
        for I, w, t, x in zip(active.tolist(), p, sig, u, strict=True)
    ]
    val, W = np.linalg.eigh(M)
    if val.min() < -1.0e-7:
        raise ArithmeticError("indefinite dual multiplier")
    full = [
        triple(list(range(n)), w / target, x)
        for w, x in zip(val, W.T, strict=True)
        if w > 1.0e-10
    ]
    data = floor_cert.form(verify.multiply(rows, dual), contacts, full)
    lo = after[0]
    hi = lo + 1
    while not floor_cert.upper(data, hi, d, a):
        hi = lo + 2 * (hi - lo)
        if hi > 4 * d:
            raise ArithmeticError("could not certify dual, try increasing --offset")
    while hi - lo > 1:
        q = (hi + lo) // 2
        if floor_cert.upper(data, q, d, a):
            hi = q
        else:
            lo = q
    proof = {
        "format": "bw-floor-v1",
        "rows": rows,
        "floor": a,
        "map": primal,
        "dual_map": dual,
        "after": after,
        "den": d,
        "upper": hi,
        "contacts": contacts,
        "full": full,
    }
    floor_cert.verify(proof)
    return proof


def run(src, dest, ratio, places, verbose, offset):
    rows = verify.read(src)["rows"]
    if dest.exists():
        r = verify.read(dest)
        verify.need(
            json.dumps(r["rows"]) == json.dumps(rows)
            and r["den"] == 10**places
            and Fraction(*r["floor"]) == ratio * len(rows) / len(rows[0]),
            "source, floor or precision mismatch",
        )
    else:
        r = solve(rows, ratio, places, verbose, offset)
        dest.parent.mkdir(parents=True, exist_ok=True)
        with dest.open("x") as f:
            f.write(json.dumps(r) + "\n")
    print(dest, floor_cert.verify(verify.read(dest)), flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("sources", type=Path, nargs="+")
    p.add_argument("--output", type=Path, required=True)
    p.add_argument(
        "--ratio", type=Fraction, default=Fraction(9, 10), help="fraction of n/m"
    )
    p.add_argument("--offset", type=float, default=1.0e-7)
    p.add_argument("--places", type=int, default=12)
    p.add_argument("--verbose", action="store_true")
    args = p.parse_args()
    for src in args.sources:
        run(
            src,
            args.output / src.name,
            args.ratio,
            args.places,
            args.verbose,
            args.offset,
        )
