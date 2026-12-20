"""Resumable search for two conditional distributions per ordinary policy.

Give each copy a fair bit, shared across all addresses of that copy.
The first proposal moves the two distributions oppositely, then allows
both to vary. Refit the common prices after every step. The floating
objective is only a search criterion. Use partition.py and both audit
programs for the actual proof.
"""

import argparse
import json
from copy import deepcopy
from hashlib import sha256
from math import floor
from pathlib import Path

import numpy as np
import pool_search as s
import scipy
from role_prices import Derivatives, boxqp
from scipy.linalg import block_diag, eigh, solve

if not __debug__:
    raise RuntimeError("assertions required")

ROOT = Path(__file__).resolve().parent
PROB_PREC = 10**15


def initialise(plan):
    global mix, K, Y, N, G, p0
    s.start(plan)
    state = s.opt.initial(plan)
    mix = s.Mix(state["menu"])
    assert [list(map(list, z)) for z in mix.unique] == plan["policies"]
    K = Derivatives(mix)
    N = K.N
    G = [ids for ids in mix.groups if len(ids) > 1]
    Y = mix.p0
    # Tangent coordinates for all policy simplices. The last entry of
    # Y is the fixed sentinel for grouped requests.
    eye = np.eye(len(Y))
    p0 = np.hstack([eye[:, ids[1:]] - eye[:, ids[:1]] for ids in G])
    return K.expr(np.array(state["x"]), np.array(state["u"]))


def cleaning(W):
    if np.min(W) < -1.0e-7:
        raise ValueError("negative")
    W = np.where(W < 1.0e-10, 0.0, W)
    for t in G:
        W[:, t] /= W[:, t].sum(1, keepdims=True)
    return W


def get(v, W, omega):
    # log F for the weighted mixture, prices shared across all branches
    values = [K.get(*K.prices(v), y) for y in W]
    shares = omega * np.array([a[0] for a in values])
    val = shares.sum()
    shares /= val
    s = len(Y)
    n = N + s * len(W)
    H = np.zeros((n, n))
    g = np.zeros(n)
    for i, ((_, gg, hh), b) in enumerate(zip(values, shares, strict=True)):
        it = np.r_[0:N, N + s * i : N + s * (i + 1)]
        g[it] += b * gg
        H[np.ix_(it, it)] += b * (hh + np.outer(gg, gg))
    H -= np.outer(g, g)
    return val, g, (H + H.T) * 0.5


def balance(v, W, omega):
    for i in range(15):
        val, g, H = get(v, W, omega)
        dv = solve(H[:N, :N], -g[:N], assume_a="sym")
        if abs(dv).max() < 5e-12:
            return v, val, g, H
        if abs(dv).max() > 1:
            raise ValueError("unstable")
        v = v + dv * min(1.0, 0.5 / abs(dv).max())
    raise ValueError("no balance")


def maxdiff(g):
    # Optimize a linear function over all centered two-branch mixtures
    d = np.zeros_like(Y)
    for t in G:
        a = t[np.argsort(-g[t])]
        d[a] = (1.0 - (2.0 * np.cumsum(Y[a]) - 2.0 * Y[a])).clip(0.0, 2.0 * Y[a]) - Y[a]
    return d


def dual(v, ws):
    # Evaluate all proposed directions in one batch.
    x, u = K.prices(v)
    mix.act.weights = mix.val
    z = mix.act.values(np.r_[x, u])
    V = (K.V @ (z[:, None] * ws[:, mix.terms].T)).T
    zz = np.ones((len(ws), 1))
    val = np.c_[V, zz]
    b = mix.blk
    h = (K.H @ (b.weights[:, None] * val[:, K.i].T * val[:, K.j].T)).T
    return (h[:, :5] * h[:, 5:]).sum(1)


def init(v, reps=100):
    # At the seed, score(s+d) plus score(s-d) cancels the linear
    # term. Rank extreme directions by the quadratic term, then
    # evaluate the full product to select a starting point.
    val, g, H = K.get(*K.prices(v), Y)
    print("base", val, abs(p0.T @ g[N:]).max(), len(G))
    D = H[N:, N:] + np.outer(g[N:], g[N:])
    Z = p0.T @ D @ p0
    eg, Q = eigh(Z)
    eh = eigh(H[:N, :N], eigvals_only=True)
    print(
        "eigen",
        eg.min(),
        eg.max(),
        sum(eg > 1e-14),
        "prices",
        eh.min(),
        eh.max(),
        min(abs(eh)),
        sum(eh < 0),
    )
    rng = np.random.default_rng(799)
    start = np.r_[(p0 @ Q[:, -5:]).T, rng.normal(size=(reps, len(Y)))]
    deltas = [maxdiff(q) for q in start]
    for i in range(9):
        nxt = []
        for d in deltas:
            r = maxdiff(D @ d)
            a = 0.5 * (d + r)
            nxt.append(max([d, r, a], key=lambda h: h @ D @ h))
        deltas = nxt
    a = np.array(deltas)
    score = (dual(v, Y + a) + dual(v, Y - a)) * 0.5
    i = score.argmax()
    print("best dual", score[i], score[i] - val, "quadratic", a[i] @ D @ a[i] * 0.5)
    return cleaning(np.array([Y + a[i], Y - a[i]]))


def improve(now, W, omega, index):
    # Eliminate common prices by implicit differentiation at stationarity.
    # A smaller regularizer on later steps resolves small correlations.
    P = block_diag(*[p0 for _ in W])
    v, val, g, H = now
    ridges = (1e-10, 1e-9, 1e-11, 1e-8) if index < 18 else (8e-13, 1e-11, 1e-10, 1e-9)
    B = H[:N, N:] @ P
    dv = -solve(H[:N, :N], B, assume_a="sym")
    Q = P.T @ H[N:, N:] @ P + B.T @ dv
    Q = (Q + Q.T) * 0.5
    d = P.T @ g[N:]
    e = eigh(Q, eigvals_only=True)
    print("eigs", e.min(), e.max(), sum(e > 1.0e-14), "grad", abs(d).max(), flush=True)
    for ridge in ridges:
        try:
            y = boxqp(W.ravel(), P, Q, d, ridge)
        except (ArithmeticError, np.linalg.LinAlgError, AssertionError) as exc:
            print("qp rejected", exc)
            continue
        cost = d @ y
        gain = 0.5 * y @ Q @ y
        delta = dv @ y
        print("candidate", ridge, cost, gain, max(abs(delta)))
        if cost + max(0.0, gain) < 1e-15:
            break
        for f in (1.0, 0.5, 0.125, 0.03, 0.005):
            try:
                if f * (cost + f * gain) < 1.0e-15:
                    continue
                trial = cleaning(W + f * (P @ y).reshape(W.shape))
                pre = balance(v + f * delta, trial, omega)
            except (np.linalg.LinAlgError, ValueError) as exc:
                print("trial rejected", str(exc))
                continue
            if pre[1] > val + 1.0e-15:
                return pre, trial
    return None


def reprice(t):
    menu = [[[n, j, *s.shelf(w)] for n, j, *w in pol if j >= 0] for pol in mix.unique]
    menu.extend([[[s.F, g["query"][1], *s.shelf(g["query"][2:])]] for g in mix.pairs])
    table = s.opt.profiles(s.opt.rows, t, menu)
    model = s.Mix(mix.menu, bb=table, R=s.opt.basepoly(t))
    assert model.unique == mix.unique
    return Derivatives(model)


def quantize(plan, W):
    out = deepcopy(plan)
    out["phases"] = []
    for row in W:
        groups = []
        for ids in G:
            a = row[ids]
            nums = [round(u * PROB_PREC) for u in a]
            nums[int(np.argmax(a))] += PROB_PREC - sum(nums)
            assert min(nums) >= 0 and sum(nums) == PROB_PREC
            groups.append([n * (s.F // PROB_PREC) for n in nums])
        out["phases"].append([1, groups])
    return out


def fit(plan, now, W, omega):
    global K
    orig = K
    Q = 10**15
    v, value, _, _ = now
    r = plan["numerator"] // Q
    try:
        for _ in range(5):
            shift = floor((value - 1 - 1.42e-12) / 97.8 * Q)
            if not shift:
                break
            r += shift
            K = reprice(r / Q)
            v, value, _, _ = balance(v, W, omega)
            print("threshold", r, "score", value, flush=True)
        if value <= 1 + 1.2e-12 or r * Q <= plan["numerator"]:
            raise ValueError("no candidate with enough margin")
        x, u = K.prices(v)
        out = quantize(plan, W)
        out.update(
            x=[round(z * 10**17) * 10**13 for z in x],
            u=[round(z * 10**17) * 10**13 for z in u],
            numerator=int(r) * Q,
        )
        return out
    finally:
        K = orig


def fingerprint(data):
    return sha256(json.dumps(data, sort_keys=True).encode()).hexdigest()


def run():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--steps", type=int, default=19)
    parser.add_argument("--emit", action="store_true")
    parser.add_argument("--verify-derivatives", action="store_true")
    args = parser.parse_args()
    if args.steps < 0:
        parser.error("negative steps")
    dest = args.directory
    dest.mkdir(parents=True, exist_ok=True)
    seed = ROOT / "shared-plan.json"
    plan = json.loads(seed.read_bytes())
    sources = [
        seed,
        Path(__file__),
        *[
            ROOT / (k + ".py")
            for k in ("pool_search", "role_prices", "optimize", "search")
        ],
    ]
    run_id = fingerprint(
        {
            "files": {f.name: sha256(f.read_bytes()).hexdigest() for f in sources},
            "numpy": np.__version__,
            "scipy": scipy.__version__,
        }
    )
    checkpoint = dest / "state.json"
    state = None
    if checkpoint.exists():
        doc = json.loads(checkpoint.read_bytes())
        state = doc["state"]
        if state["input"] != run_id or fingerprint(state) != doc["digest"]:
            raise ValueError("wrong search inputs or modified checkpoint")
        step = state["step"]
        stop = state["stopped"]
        print("restoring", step, "score", state["score"], flush=True)
        if args.steps < step:
            raise ValueError("checkpoint is later than requested step")
        if (step == args.steps or stop) and not args.verify_derivatives:
            if not args.emit:
                return
            receipt = dest / f"trial{step}.sha256"
            if receipt.exists():
                trial = dest / f"trial{step}.json"
                assert (
                    receipt.read_text() == sha256(trial.read_bytes()).hexdigest() + "\n"
                )
                print("candidate already saved", trial, flush=True)
                return
    v = initialise(plan)
    if args.verify_derivatives:
        K.verify(*K.prices(v), Y)
    omega = np.array([0.5, 0.5])
    if state is None:
        step = 0
        stop = False
        W = init(v)
    else:
        v = np.array(state["v"])
        W = np.array(state["weights"])
        assert W.shape == (2, len(Y)) and np.max(abs(W - cleaning(W))) < 1e-13
    now = balance(v, W, omega)
    if state is not None:
        assert abs(now[1] - state["score"]) < 3e-15
    while True:
        v, value, g, _ = now
        print("iteration", step, value, "residual", abs(g[:N]).max(), flush=True)
        state = {
            "step": step,
            "score": value,
            "input": run_id,
            "v": v.tolist(),
            "weights": W.tolist(),
            "stopped": stop,
        }
        tmp = dest / "state.part"
        tmp.write_text(
            json.dumps({"state": state, "digest": fingerprint(state)}) + "\n"
        )
        tmp.replace(checkpoint)
        if step >= args.steps or stop:
            break
        changed = improve(now, W, omega, step)
        if changed is None:
            stop = True
        else:
            now, W = changed
            step += 1
    if args.emit:
        trial = dest / f"trial{step}.json"
        s.write_new(trial, fit(plan, now, W, omega))
        digest = sha256(trial.read_bytes()).hexdigest()
        trial.with_suffix(".sha256").write_text(digest + "\n")
        print("candidate only", trial, digest, flush=True)


if __name__ == "__main__":
    run()
