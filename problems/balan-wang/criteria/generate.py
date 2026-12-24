"""Regenerate exact certificates starting from an already certified row-budget class.

This numerical generator is not imported by check.py. A completed file is verified
before it becomes a checkpoint. Seed files live in the sibling four directory.
"""

import argparse
import json
import os
import sys
from pathlib import Path

import numpy as np
from scipy.linalg import qr
from scipy.optimize import linprog, minimize, nnls, root

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "four"))
import check
import discover
import equilibrium
import systems
import verify
from exact import SCALE

sets = discover.SETS
indices = np.triu_indices(4)


def seed(c):
    d = json.loads((verify.CASES / f"class-{c:02}.json").read_text())
    _, z = verify.check_case(d)
    if max(check.patterns.normalforms(z)) != list(check.patterns.classes())[c][0]:
        raise ValueError("wrong starting class")
    return d


def start(c):
    d = seed(c)
    a = equilibrium.unpack(
        [i / SCALE for i in d["center"]], [verify.BASES[i] for i in d["blocks"]]
    )[0]
    return np.array(a)


def fit(x, case):
    if case == "ortho":
        x = np.linalg.qr(x)[0]
    s0 = np.sign(np.linalg.det(x[sets]))
    cache = {}

    def cons(z):
        if "z" not in cache or not np.array_equal(z, cache["z"]):
            a = z[:-1].reshape(7, 4)
            h = a[sets]
            u, s, v = np.linalg.svd(h)
            sign = np.sign(np.linalg.det(h)) * s0
            g = np.zeros((35, 7, 4))
            g[np.arange(35)[:, None], sets] = (
                u[:, :, -1, None] * v[:, None, -1, :] * sign[:, None, None]
            )
            cache.update(
                z=z.copy(),
                v=s[:, -1] * sign - z[-1],
                j=np.c_[g.reshape(35, -1), -np.ones(35)],
            )
        return cache

    def rhs(z):
        a = z[:-1].reshape(7, 4)
        if case == "ortho":
            return (a.T @ a - np.eye(4))[indices]
        return np.array([np.sum(a**2) - 7])

    def eqjac(z):
        a = z[:-1].reshape(7, 4)
        if case == "ortho":
            g = np.zeros((10, 7, 4))
            for h, (k, l) in enumerate(zip(*indices)):
                g[h, :, k] += a[:, l]
                g[h, :, l] += a[:, k]
            return np.c_[g.reshape(10, 28), np.zeros(10)]
        return np.r_[2 * a.ravel(), 0][None, :]

    initial = np.linalg.svd(x[sets], compute_uv=False)[:, -1].min()
    res = minimize(
        lambda z: -z[-1],
        np.r_[x.ravel(), initial],
        jac=lambda z: np.r_[np.zeros(28), -1],
        method="SLSQP",
        constraints=[
            {
                "type": "ineq",
                "fun": lambda z: cons(z)["v"],
                "jac": lambda z: cons(z)["j"],
            },
            {"type": "eq", "fun": rhs, "jac": eqjac},
        ],
        options={"ftol": 1.0e-13, "maxiter": 150},
    )
    a = res.x[:-1].reshape(7, 4)
    if not np.all(np.sign(np.linalg.det(a[sets])) == s0):
        raise ArithmeticError("wall crossed")
    return a


def kkt(a, case):
    a = a @ np.linalg.qr(a[:4].T)[0]
    left, sv, right = np.linalg.svd(a[sets])
    t = sv[:, -1].min()
    active = np.flatnonzero(sv[:, -1] < t + 1.0e-7)
    v = left[active, :, -1]
    u = right[active, -1, :]
    y = np.zeros((len(active), 7))
    y[np.arange(len(active))[:, None], sets[active]] = v
    if case == "ortho":
        force = (y - t * u @ a.T)[:, :, None] * u[:, None, :]
    else:
        force = y[:, :, None] * u[:, None, :] - t * a[None, :, :] / 7
    prob = nnls(
        np.r_[force.reshape(len(u), -1).T, np.ones((1, len(u)))], np.r_[np.zeros(28), 1]
    )[0]
    prob /= prob.sum()
    if min(prob) <= 0:
        raise ArithmeticError("zero weight")
    w = np.sqrt(prob)[:, None]
    u *= w
    v *= w
    if case == "ortho":
        d = t * (u.T @ u)[indices]
    else:
        d = np.array([])
    z = np.r_[a[np.tril_indices(7, m=4)], t, u.ravel(), v.ravel(), d]
    return a, active.tolist(), t, u, v, z


def solve_k(c=6):
    d = seed(c)
    a, t, u, v, b = equilibrium.unpack(
        [i / SCALE for i in d["center"]], [verify.BASES[i] for i in d["blocks"]]
    )
    a, u, v, b = map(np.array, (a, u, v, b))
    labels = d["blocks"]
    k = len(labels)
    idx = sets[labels]

    def unpack(z):
        a = np.zeros((7, 4))
        a[np.tril_indices(7, m=4)] = z[:22]
        return (
            a,
            z[22],
            z[23 : 23 + 4 * k].reshape(-1, 4),
            z[23 + 4 * k : -7].reshape(-1, 4),
            z[-7:],
        )

    def diff(z):
        x, t, u, v, b = unpack(z)
        r = x @ np.linalg.inv(x.T @ x)
        eta = 0.75 * t * t
        y = np.zeros((k, 7))
        y[np.arange(k)[:, None], idx] = v
        force = (
            y.T @ u - b[:, None] * x + eta * (np.eye(7) - r @ x.T) @ (b[:, None] * r)
        )
        return np.r_[
            np.sum(x * x, axis=1) - eta * np.sum(x * r, axis=1) - 1,
            np.sum(u * u) - 1,
            (np.einsum("ijk,ik->ij", x[idx], u) - t * v).ravel(),
            (np.einsum("ijk,ij->ik", x[idx], v) - t * u).ravel(),
            force[np.tril_indices(7, m=4)],
        ]

    z = np.r_[a[np.tril_indices(7, m=4)], t, u.ravel(), v.ravel(), b]
    v0 = root(diff, z, tol=1.0e-12)
    a, t, u, v, b = unpack(v0.x)
    norms = np.linalg.svd(a[sets], compute_uv=False)[:, -1]
    if np.linalg.norm(diff(v0.x)) > 1.0e-9 or min(norms) < t - 1.0e-8:
        raise ValueError("failed K estimate")
    y = a @ np.linalg.inv(a.T @ a)
    z = np.r_[v0.x, 0.75 * t * t, y.ravel(), (a.T @ (b[:, None] * y)).ravel()]
    return a, labels, t, u, v, z


def lptest(g, gram, mat, y, penalty=None, margin=0.001):
    proj = np.linalg.svd(mat.T, full_matrices=False)[0][:, :22].T
    cuts = []
    rhs = []
    if penalty is None:
        penalty = np.zeros_like(gram)
    for step in range(250):
        x = linprog(
            np.r_[np.ones(105) * 1.0e-5, np.ones(105)],
            A_ub=np.array(cuts) if step else None,
            b_ub=np.array(rhs) if step else None,
            A_eq=proj @ np.c_[mat.T, -mat.T],
            b_eq=proj @ g,
            bounds=(0, None),
            method="highs",
            options={
                "primal_feasibility_tolerance": 1e-9,
                "dual_feasibility_tolerance": 1e-9,
            },
        )
        if not x.success:
            raise ArithmeticError("could not find dual multipliers")
        pos, neg = np.split(x.x, 2)
        h = gram - y.T @ (neg[:, None] * y) / 8 + np.ones((35, 35)) / 35
        val, q = np.linalg.eigh(h - penalty)
        if val[0] > margin * 0.96:
            return pos - neg
        for i in np.flatnonzero(val < margin):
            w = q[:, i]
            cuts.append(np.r_[np.zeros(105), 0.125 * (y @ w) ** 2])
            rhs.append(w @ (gram - penalty) @ w - margin)
    raise ArithmeticError("cut count exceeded")


def polish(mode, ids, z):
    bases = [verify.BASES[j] for j in ids]
    eq = systems.equations(mode, bases)
    x = [round(float(w) * SCALE) for w in z]
    for step in range(7):
        f, jac = systems.evaluate(eq, x)
        if max(map(abs, f)) < 10**10 * SCALE**2:
            break
        inv = systems.invert(jac)
        x = [
            x[i] - sum(a * b for a, b in zip(row, f, strict=True)) // SCALE**3
            for i, row in enumerate(inv)
        ]
    return x


def propose(c, kind):
    if kind == "clipped":
        a, labels, t, u, v, z = solve_k(c)
    else:
        a, labels, t, u, v, z = kkt(fit(start(c), kind), kind)
    center = polish(kind, labels, z)
    base = [verify.BASES[j] for j in labels]
    a, t, u, v, b, eta, _, _ = systems.unpack(kind, base, [s / SCALE for s in center])
    a, u, v, b = map(np.asarray, (a, u, v, b))
    if kind == "ortho":
        test = a @ u.T
        cap = 1.0
    else:
        d = b / t if kind == "clipped" else np.ones(7) / 7
        test = d[:, None] * a @ np.linalg.solve(u.T @ u, u.T)
        cap = 1 + eta if kind == "clipped" else 7.0
    eye = np.eye(35)
    g = np.zeros(35)
    gram = np.zeros((35, 35))
    for l, idx in enumerate(labels):
        s = verify.BASES[idx]
        for j in sorted(set(range(7)) - set(s)):
            q = a[j] @ np.linalg.inv(a[list(s)])
            for k, i in enumerate(s):
                e = eye[verify.INDEX[tuple(sorted(set(s) - {i} | {j}))]] - eye[idx]
                cc = q[k] * test[j, l] * v[l, k]
                if cc <= 0:
                    raise ArithmeticError("exchange sign")
                rat = abs(q[k]) * np.sqrt(cap) / t
                g += cc * e
                arg = max(1.0, np.ceil(4096 * np.expm1(np.log(rat) / 64))) / 64
                fac = ((1 - arg / 64) ** 64 - 1 + arg) / arg**2
                gram += fac * cc * np.outer(e, e)
    mat, y = discover.tangent(a)
    penalty = None
    if kind == "clipped":
        pi = np.linalg.det(a[sets]) ** 2
        pi /= pi.sum()
        h = d[sets].sum(axis=1)
        h -= pi @ h
        g -= 0.75 * t * pi * h
        penalty = 0.08 * (np.diag(pi) - np.outer(pi, pi))
    for m in [0.0025, 0.0022, 0.002] if kind == "clipped" else [0.001, 0.0004, 0.0001]:
        try:
            alpha = lptest(g, gram, mat, y, penalty, m)
            break
        except ArithmeticError:
            continue
    else:
        raise ArithmeticError("no multiplier proof")
    piv = qr(mat[:, verify.FREE].T, pivoting=True, mode="economic")[2][
        : len(verify.FREE)
    ]
    return {
        "format": check.VERSION,
        "kind": kind,
        "blocks": labels,
        "center": center,
        "pivots": piv.tolist(),
        "multipliers": [round(float(y) * SCALE) for y in alpha],
    }


def generate(folder, labels, kinds):
    folder.mkdir(parents=True, exist_ok=True)
    classes = list(check.patterns.classes())
    for k in labels:
        for mode in kinds:
            if mode == "clipped" and k != 6:
                continue
            path = folder / f"{mode}-{k:02}.json"
            existing = path.exists()
            rec = json.loads(path.read_text()) if existing else propose(k, mode)
            t, z = check.check(rec, mode)
            if max(check.patterns.normalforms(z)) != classes[k][0]:
                raise ValueError("checkpoint class changed")
            if not existing:
                temp = path.with_suffix(".tmp-" + str(os.getpid()))
                with temp.open("x") as f:
                    f.write(json.dumps(rec, indent=2) + "\n")
                os.replace(temp, path)
            print(
                "rechecked" if existing else "certified",
                path,
                verify.decimal(t.lo),
                flush=True,
            )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--folder", type=Path, default=Path(".runs/criteria"))
    p.add_argument(
        "--classes",
        type=int,
        nargs="+",
        choices=range(11),
        default=[6] + [i for i in range(11) if i != 6],
    )
    p.add_argument("--kinds", choices=systems.FIELDS, nargs="+", default=systems.FIELDS)
    args = p.parse_args()
    generate(args.folder, args.classes, args.kinds)
