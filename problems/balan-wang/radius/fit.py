"""Generate certificates for seven-row robustness to independent channel errors.
The numerical optimizer starts from a certified chart for each determinant sign class.
Its output is checked before a record is written.
"""

import argparse
import json
import os
from itertools import combinations
from pathlib import Path

import criterion
import discover
import generate
import numpy as np
import patterns
import systems
import verify
from exact import SCALE
from scipy.linalg import qr
from scipy.optimize import minimize, nnls


def align(a):
    n, m = a.shape
    sets = np.array(list(combinations(range(n), m)))
    Z = np.einsum("ij,kjl->kil", a, np.linalg.inv(a[sets]))
    C = np.array([np.setdiff1d(np.arange(n), s) for s in sets])
    S = np.sign(Z[np.arange(len(sets))[:, None], C]).astype(int)
    same = np.all(S == S[:, :, :1] * S[:, :1, :] * S[:, :1, :1], axis=(1, 2))
    return sets[same], S[same, 0, :], np.flatnonzero(same)


def probe(x):
    x = x @ np.linalg.qr(x[:4].T)[0]
    n, m = x.shape
    ids = np.tril_indices(n, m=m)
    sets, sgn, subset = align(x)
    s0 = np.sign(np.linalg.det(x[sets]))

    def rec(z):
        a = np.zeros((n, m))
        a[ids] = z[:-1]
        return a

    def cons(z):
        a = rec(z)
        mat = a[sets]
        Ai = np.linalg.inv(mat)
        v = np.einsum("kij,kj->ki", Ai, sgn)
        t = 1 / np.linalg.norm(v, axis=1)
        u = t[:, None] * v
        w = t[:, None] * np.einsum("kij,ki->kj", Ai, u)
        g = np.zeros((len(sets), n, m))
        rowfactor = np.sign(np.linalg.det(mat)) * s0
        g[np.arange(len(sets))[:, None], sets] = w[:, :, None] * u[:, None, :]
        return (
            t * rowfactor - z[-1],
            np.c_[g[:, ids[0], ids[1]] * rowfactor[:, None], -np.ones(len(g))],
            t,
            u,
            w,
            g,
        )

    z = np.r_[x[ids], 0.0]
    before = min(cons(z)[0])
    z[-1] = before

    def eq(z):
        a = rec(z)
        v = np.eye(n)[:, :, None] * a[None, :, :]
        return (np.sum(a * a, axis=1) - 1) * 0.5, np.c_[
            v[:, ids[0], ids[1]], np.zeros(n)
        ]

    res = minimize(
        lambda z: -z[-1],
        z,
        jac=lambda _: np.r_[np.zeros(len(z) - 1), -1.0],
        method="SLSQP",
        constraints=[
            {"type": kind, "fun": lambda z, f=f: f(z)[0], "jac": lambda z, f=f: f(z)[1]}
            for kind, f in [("ineq", cons), ("eq", eq)]
        ],
        options={"ftol": 5e-14, "maxiter": 250},
    )
    a = rec(res.x)
    gap, _, t, u, w, g = cons(res.x)
    active = gap < 1.0e-7
    same = (
        np.all(
            np.sign(np.linalg.det(x[generate.sets]))
            == np.sign(np.linalg.det(a[generate.sets]))
        )
        if m == 4
        else True
    )
    if not same or not res.success:
        raise ArithmeticError("numerical fit failed")
    t = min(t)
    u, w, g, sg = u[active], w[active], g[active], sgn[active]
    force = g - np.einsum("kij,ij->ki", g, a)[:, :, None] * a[None, :, :]
    mtx = force.reshape(len(g), -1).T
    pr, deficit = nnls(np.r_[mtx, np.ones((1, len(g)))], np.r_[np.zeros(m * n), 1.0])
    if deficit > 1e-5 or min(pr) <= 0:
        raise ArithmeticError("KKT fit failed")
    d = np.einsum("kij,ij->i", g * pr[:, None, None], a)
    sign = sg[:, 0:1].copy()
    sg = sg * sign
    z = np.r_[a[ids], t, (u * sign).ravel(), (w * sign).ravel(), pr, d]
    return subset[active].tolist(), sg.tolist(), z


def certify(ids, sgn, z):
    eq = criterion.equations(ids, sgn)
    x = [round(float(y) * SCALE) for y in z]
    for _ in range(7):
        f, jac = systems.evaluate(eq, x)
        if max(map(abs, f)) < 10**10 * SCALE**2:
            break
        inv = systems.invert(jac)
        x = [
            x[i] - sum(b * a for a, b in zip(row, f, strict=True)) // SCALE**3
            for i, row in enumerate(inv)
        ]
    a, t, u, _, w, b = criterion.unpack(len(ids), [v / SCALE for v in x])
    a, u, w, b = map(np.array, (a, u, w, b))
    test = (b / t)[:, None] * a @ np.linalg.solve((u.T * w) @ u, u.T * w)
    eye = np.eye(35)
    g = np.zeros(35)
    gram = np.zeros((35, 35))
    for l, idx in enumerate(ids):
        s = verify.BASES[idx]
        for j in sorted(set(range(7)) - set(s)):
            q = a[j] @ np.linalg.inv(a[list(s)])
            for k, i in enumerate(s):
                e = eye[verify.INDEX[tuple(sorted(set(s) - {i} | {j}))]] - eye[idx]
                cc = q[k] * test[j, l] * sgn[l][k]
                if cc <= 0:
                    raise ArithmeticError("exchange sign")
                g += cc * e
                arg = (
                    max(1.0, np.ceil(4096 * np.expm1(np.log(abs(q[k]) / t) / 64))) / 64
                )
                fac = ((1 - arg / 64) ** 64 - 1 + arg) / arg**2
                gram += fac * cc * np.outer(e, e)
    mat, y = discover.tangent(a)
    for margin in [0.001, 0.0003, 0.00003]:
        try:
            alpha = generate.lptest(g, gram, mat, y, margin=margin)
            break
        except ArithmeticError:
            continue
    else:
        raise ArithmeticError("no multiplier proof")
    piv = qr(mat[:, verify.FREE].T, pivoting=True, mode="economic")[2][
        : len(verify.FREE)
    ]
    return {
        "format": criterion.VERSION,
        "blocks": ids,
        "signs": sgn,
        "center": x,
        "pivots": piv.tolist(),
        "multipliers": [round(float(v) * SCALE) for v in alpha],
    }


def generate_records(folder, keys):
    folder.mkdir(parents=True, exist_ok=True)
    classes = list(patterns.classes())
    for k in keys:
        path = folder / f"class-{k:02}.json"
        old = path.exists()
        obj = (
            json.loads(path.read_text()) if old else certify(*probe(generate.start(k)))
        )
        t, signs = criterion.check(obj)
        if max(patterns.normalforms(signs)) != classes[k][0]:
            raise ValueError("class membership")
        if not old:
            tmp = path.with_suffix(".tmp-" + str(os.getpid()))
            with tmp.open("x") as file:
                file.write(json.dumps(obj, indent=2) + "\n")
            os.replace(tmp, path)
        print(k, len(obj["blocks"]), verify.decimal(t.lo), flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--folder", type=Path, default=Path(".runs/radius"))
    p.add_argument(
        "--classes",
        type=int,
        nargs="+",
        choices=range(11),
        default=[6] + [j for j in range(11) if j != 6],
    )
    args = p.parse_args()
    generate_records(args.folder, args.classes)
