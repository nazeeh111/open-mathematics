"""Reproduce a proposed four-phase schedule with fixed 44-pool geometry.

All numerical scores guide the search. Use partition.py and the independent
checks for proof. Run from the problem directory with NumPy and SciPy.
"""

import argparse
import json
from math import floor
from pathlib import Path

import lottery_search as l
import numpy as np
import phase_search as z
from role_prices import boxqp
from scipy.linalg import block_diag, solve

if not __debug__:
    raise RuntimeError("assertions required")

ROOT = Path(__file__).resolve().parent
S = 10**15


def save(p, doc):
    tmp = p.with_suffix(".tmp")
    tmp.write_text(json.dumps({"data": doc, "checksum": z.fingerprint(doc)}))
    tmp.replace(p)


def read(p):
    obj = l.read(p)
    assert obj["checksum"] == z.fingerprint(obj["data"])
    return obj["data"]


def centered(v, y, seed):
    rng = np.random.default_rng(seed)
    f, g, H = z.K.get(*z.K.prices(v), y)
    n = z.N
    A = H[n:, n:] + np.outer(g[n:], g[n:])
    # Search for a large quadratic term on the box |u|<=y, sum u=0 per menu
    subsets = [ids[y[ids] > 0] for ids in z.G]
    subsets = [ids for ids in subsets if len(ids) > 1]
    q = len(y)

    def support(score):
        out = np.zeros_like(score)
        for ids in subsets:
            ix = ids[np.argsort(-score[:, ids], axis=1)]
            t = y[ix]
            raw = (1 - 2 * (t.cumsum(1) - t)).clip(0, 2 * t) - t
            np.put_along_axis(out, ix, raw, axis=1)
        return out

    D = support(rng.normal(size=(212, q)))
    for _ in range(9):
        for k in rng.permutation(len(subsets)):
            ids = subsets[k]
            B = D @ A[:, ids]
            order = ids[np.argsort(-B, axis=1)]
            t = y[order]
            raw = (1 - 2 * (t.cumsum(1) - t)).clip(0, 2 * t) - t
            np.put_along_axis(D, order, raw, axis=1)
    assert abs(np.minimum(y[None, :] - abs(D), 0)).max() < 1e-12
    for a in z.G:
        assert abs(D[:, a].sum(1)).max() < 1e-12
    score = (z.dual(v, y + D) + z.dual(v, y - D)) * 0.5
    m = score.argmax()
    print(
        "split",
        seed,
        "best",
        score[m] - f,
        "median",
        np.median(score) - f,
        "direction",
        D[m] @ A @ D[m] * 0.5,
        flush=True,
    )
    return z.cleaning(np.array([y + D[m], y - D[m]]))


def proposal(now, W, o, expand):
    v, val, g, H = now
    n = z.N
    L = len(W)
    ref = o.argmax()
    dm = np.delete(np.eye(L) - np.eye(L)[:, [ref]], ref, axis=1)
    # each column e_j-e_ref
    assert abs(dm.sum(0)).max() == 0
    # retain active coordinates plus directions with favorable prices
    matrices = []
    eye = np.eye(W.shape[1])
    grad = g[n:].reshape(W.shape)
    for i, row in enumerate(W):
        columns = []
        for ids in z.G:
            r = ids[row[ids].argmax()]
            ok = ids[
                (row[ids] > 0)
                | ((grad[i, ids] - grad[i, r]) > (2e-15 if expand else 1))
            ]
            cols = ok[ok != r]
            if len(cols):
                columns.append(eye[:, cols] - eye[:, [r]])
        matrices.append(np.hstack(columns) if columns else np.zeros((len(row), 0)))
    # A step changes phase mass by dm and multiplies the proposed
    # conditional increment by old_mass/new_mass. The unconditional
    # menu probabilities then move affinely. Eliminate the common
    # stationary prices by solving for their first variation.
    P = block_diag(*matrices)
    vals = [z.K.get(*z.K.prices(v), y) for y in W]
    a = np.array([f / val for f, b, h in vals])
    diff = ((np.stack([b[:n] for f, b, h in vals]) - g[:n]) * a[:, None]).T @ dm
    u = a @ dm
    b = P.T @ g[n:]
    B = np.c_[H[:n, n:] @ P, diff]
    dv = -solve(H[:n, :n], B, assume_a="sym")
    Q = (
        np.block(
            [[P.T @ H[n:, n:] @ P, -np.outer(b, u)], [-np.outer(u, b), -np.outer(u, u)]]
        )
        + B.T @ dv
    )
    Q = (Q + Q.T) / 2
    M = block_diag(P, dm)
    M[:-L, -L + 1 :] = (W[:, :, None] * (dm / o[:, None])[:, None, :]).reshape(
        -1, L - 1
    )
    d = np.r_[b, u]
    print(
        "n",
        len(d),
        "diff",
        max(abs(u)),
        "active",
        int(np.count_nonzero(W) - len(W) * (len(z.mix.groups) + 1)),
        "norm",
        max(abs(d)),
    )
    assert abs(o.sum() - 1) < 3e-14
    return Q, d, dv, P, M, dm


def better(now, W, o, j, allow):
    v, val, _, _ = now
    Q, d, dv, P, M, dm = proposal(now, W, o, allow)
    w = np.r_[W.ravel(), o]
    mask = abs(M).max(1) > 0
    for eps in (
        [7e-12, 5e-11, 1e-12, 5e-10] if j < 3 else [4e-13, 8e-14, 1e-12, 1e-11, 5e-10]
    ):
        try:
            y = boxqp(w[mask], M[mask], Q, d, eps)
        except (
            AssertionError,
            ArithmeticError,
            ValueError,
            np.linalg.LinAlgError,
        ) as error:
            print("bad qp", eps, str(error), flush=True)
            continue
        shift = dm @ y[-len(o) + 1 :]
        inc = (P @ y[: P.shape[1]]).reshape(W.shape)
        p = d @ y
        q = 0.5 * y @ Q @ y
        t = dv @ y
        print("qp", eps, p, q, shift.round(6), max(abs(t)), flush=True)
        for back in (1, 0.5, 0.25, 0.125, 0.04, 0.01, 0.001):
            if back * (p + back * q) < 9e-16:
                continue
            om = o + back * shift
            if om.min() < 0.001:
                continue
            try:
                pred = z.cleaning(W + back * inc * (o / om)[:, None])
                nxt = z.balance(v + back * t, pred, om)
            except (ValueError, ArithmeticError, np.linalg.LinAlgError):
                continue
            if nxt[1] > val + 8e-16:
                return nxt, pred, om


def fit(original, folder, limit, stamp):
    v, W, o = original
    checkpoint = folder / "iterate.json"
    if checkpoint.is_file():
        state = read(checkpoint)
        assert state["stamp"] == stamp
        v, W, o = np.array(state["v"]), np.array(state["W"]), np.array(state["weights"])
        j = state["step"]
        assert 0 <= j <= limit
        now = z.balance(v, W, o)
        assert abs(now[1] - state["val"]) < 4e-15
        print("resuming", j, flush=True)
    else:
        now = z.balance(v, W, o)
        v = now[0]
        W = np.vstack([centered(v, row, k + 123) for k, row in enumerate(W)])
        o = np.repeat(o * 0.5, 2)
        now = z.balance(v, W, o)
        j = 0
    while True:
        print("step", j, "score", now[1], "phases", o.round(8), flush=True)
        state = {
            "stamp": stamp,
            "step": j,
            "val": now[1],
            "v": now[0].tolist(),
            "W": W.tolist(),
            "weights": o.tolist(),
        }
        save(checkpoint, state)
        if j >= limit:
            break
        new = better(now, W, o, j, j % 2 == 1)
        if new is None and j % 2 == 0:
            new = better(now, W, o, j, True)
        if new is None:
            break
        now, W, o = new
        j += 1
    return state


def price(p, state):
    v, W, o = np.array(state["v"]), np.array(state["W"]), np.array(state["weights"])
    m = np.rint(o * S).astype(np.int64)
    m[o.argmax()] += S - m.sum()
    om = m / S
    p = z.quantize(p, W)
    for j, w in enumerate(p["phases"]):
        w[0] = int(m[j])
    Y = W.copy()
    for row, (_, vec) in zip(Y, p["phases"], strict=True):
        for ids, prob in zip(z.G, vec, strict=True):
            row[ids] = np.asarray([k / 10**42 for k in prob])
    print(
        "round", np.max(abs(Y - W)), max(abs(o - om)), "low", Y[Y > 0].min(), flush=True
    )
    n0 = p["numerator"] // S
    t = n0 + floor((state["val"] - 1 - 1.14e-12) * S / 97.8)
    for _round in range(4):
        z.K = z.reprice(t / S)
        for _ in range(10):
            val, g, H = z.get(v, Y, om)
            dv = solve(H[: z.N, : z.N], -g[: z.N], assume_a="sym")
            print("price", t, val, max(abs(dv)), max(abs(g[: z.N])), flush=True)
            if max(abs(dv)) > 0.25:
                raise ValueError
            v += dv
            if max(abs(dv)) < 3e-15:
                break
        if 1 + 1.06e-12 < val < 1 + 1.24e-12:
            break
        t += round((val - 1 - 1.14e-12) * S / 97.8)
    else:
        raise ValueError
    assert t > n0 and max(abs(g[: z.N])) < 1e-14
    x, u = z.K.prices(v)
    p.update(
        numerator=t * S,
        x=[round(t * 10**18) * 10**12 for t in x],
        u=[round(t * 10**18) * 10**12 for t in u],
    )
    print("t", t, x.min(), x.max(), u.min(), u.max())

    return p


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--steps", type=int, default=18, help="final step index")
    parser.add_argument(
        "--emit", action="store_true", help="round and save the proposed plan"
    )
    args = parser.parse_args()
    if args.steps < 0:
        parser.error("negative steps")
    args.directory.mkdir(exist_ok=True, parents=True)
    p = l.read(ROOT / "biased-plan.json")
    stamp = l.fingerprint(p, l.digest(Path(__file__)))
    dest = args.directory / f"phase4-{args.steps}.json"
    receipt = dest.with_suffix(".receipt")
    if receipt.exists():
        rec = l.read(receipt)
        if rec != {"stamp": stamp, "steps": args.steps, "digest": l.digest(dest)}:
            raise ValueError("changed search inputs or saved plan")
        print("checked and reused", dest, rec["digest"])
        return
    state = fit(l.vectors(p), args.directory, args.steps, stamp)
    if args.emit:
        trial = price(p, state)
        if dest.exists():
            if l.read(dest) != trial:
                raise ValueError("the path contains a different proposal")
        else:
            l.s.write_new(dest, trial)
        record = {"stamp": stamp, "steps": args.steps, "digest": l.digest(dest)}
        l.s.write_new(receipt, record)
        print("saved", dest, record["digest"])


if __name__ == "__main__":
    main()
