"""Resumable two-phase fit for the seven-cycle matching construction.

Start from recombined-plan.json. The second stage tries a short list of
additional instructions and keeps those active in at least one phase.
The numerical optimization is separate from all proof checks.
"""

import argparse
import json
import sys
from copy import deepcopy
from hashlib import sha256
from math import floor
from pathlib import Path

import numpy as np
import phase_search as z
import pool_search as s
import scipy
from role_prices import boxqp
from scipy.linalg import block_diag, solve

if not __debug__:
    raise RuntimeError("assertions required")
ROOT = Path(__file__).resolve().parent

# A shortlist obtained by pricing changes at the two conditional laws.
# Entries consist of the distinguished position followed by the list.
# Negative position -1 denotes a supply instruction.
QUARTETS = [
    [3, 37, 38, 3, 6],
    [3, 26, 38, 3, 6],
    [3, 44, 45, -20, 6],
    [3, 37, 34, -29, 6],
    [3, 26, 34, -29, 6],
]
EXTRA = {
    11: [[0, 6, -27, -33]],
    12: [[0, 7, 12, -32]],
    21: [[-1, -38]],
    30: [[-1, 11]],
    46: [[-1, -19], [-1, -42]],
    47: [[-1, -44]],
    53: [[-1, -34]],
    55: [[-1, 15], [-1, -34]],
    87: [[0, 6, -22, -32]],
    92: QUARTETS,
    93: [[3, 43, 34, -38, 6], [3, 25, 34, 41, 6], *QUARTETS[-2:], *QUARTETS[:2]],
    97: [[0, 7, 48, 40]],
    108: QUARTETS,
}


def read(path):
    return json.loads(path.read_bytes())


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def fingerprint(plan, target):
    names = [
        "lottery_search",
        "phase_search",
        "pool_search",
        "role_prices",
        "optimize",
        "search",
        "leafdag",
        "bilateral",
        "slots",
        "check",
    ]
    sources = [ROOT / (name + ".py") for name in names]
    sources.extend(
        [
            ROOT / "slots.json",
            ROOT / "labels-plan.json",
            ROOT.parent / "marks" / "ingredients.json.gz",
        ]
    )
    return z.fingerprint(
        [
            plan,
            target,
            [digest(p) for p in sources],
            sys.version,
            np.__version__,
            scipy.__version__,
        ]
    )


# At the current probabilities a, perturb each conditional row W by
# dW*a/(a+da). This makes the unconditional masses affine in the step.
# In the unlogged mixture the mixed derivative of action and phase
# vanishes. The log contributes only the product of the gradients.


def jets(v, W, om, alpha):
    val, g, H = z.get(v, W, om)
    f, b, _ = z.get(v, W, np.array([1.0, 0.0]))
    a = (f / val - 1) / (1 - alpha)
    b = (f / val) * (b - g) / (1 - alpha)
    n = z.N
    b[n:] = -a * g[n:]
    P = block_diag(*[z.p0 for _ in W])
    B = np.column_stack([H[:n, n:] @ P, b[:n]])
    # Implicit derivative of the stationary prices.
    dv = -solve(H[:n, :n], B, assume_a="sym")
    Q = (
        np.block(
            [
                [P.T @ H[n:, n:] @ P, (P.T @ b[n:])[:, None]],
                [(P.T @ b[n:])[None, :], np.array([[-a * a]])],
            ]
        )
        + B.T @ dv
    )
    Q = 0.5 * (Q + Q.T)
    D = np.r_[P.T @ g[n:], a]
    matrix = block_diag(P, np.array([[1.0], [-1.0]]))
    matrix[:-2, -1] = (
        W * np.array([1.0 / alpha, -1.0 / (1.0 - alpha)])[:, None]
    ).ravel()
    return Q, D, dv, matrix


def optimize(P, alpha, save, sig, reps):
    v, W, om = P
    first = 0
    if save.is_file():
        a = read(save)
        assert a["src"] == sig and a["hash"] == z.fingerprint(a["state"])
        a = a["state"]
        v, W, alpha, first = np.array(a["v"]), np.array(a["W"]), a["alpha"], a["i"]
        print("resuming", first)
    om = np.array([alpha, 1 - alpha])
    if first:
        now = (v, *z.get(v, W, om))
        assert abs(now[1] - a["val"]) < 1e-13
    else:
        now = z.balance(v, W, om)
    for i in range(first, reps + 1):
        v, val, _g, _H = now
        Q, D, dv, M = jets(v, W, om, alpha)
        print(
            "fit",
            i,
            alpha,
            val,
            (val - 1) / 97.8,
            "gap",
            D[-1],
            "curv",
            Q[-1, -1],
            flush=True,
        )
        if i and i > first:
            doc = {
                "alpha": float(alpha),
                "v": v.tolist(),
                "W": W.tolist(),
                "val": val,
                "i": i,
                "src": sig,
            }
            tmp = save.with_suffix(".part")
            tmp.write_text(
                json.dumps({"src": sig, "state": doc, "hash": z.fingerprint(doc)})
            )
            tmp.replace(save)
        if i == reps:
            break
        ok = False
        for ridge in (1.0e-12, 1.0e-13, 1.0e-11, 1.0e-10, 1.0e-9):
            try:
                y = boxqp(np.r_[W.ravel(), alpha, 1 - alpha], M, Q, D, ridge)
            except (ArithmeticError, np.linalg.LinAlgError, AssertionError):
                continue
            dt = dv @ y
            dg = D @ y
            dd = 0.5 * y @ (Q @ y)
            dy = M @ y - y[-1] * M[:, -1]
            print("try", ridge, y[-1], dg, dd, max(abs(dt)), flush=True)
            for u in (1.0, 0.5, 0.25, 0.125, 0.04, 0.01, 0.002):
                if u * (dg + u * dd) < 8e-16:
                    continue
                f = alpha + u * y[-1]
                if not (0.001 < f < 0.9999):
                    continue
                try:
                    o = np.array([f, 1 - f])
                    pred = z.cleaning(
                        W + u * (om / o)[:, None] * dy[:-2].reshape(W.shape)
                    )
                    cand = z.balance(v + u * dt, pred, o)
                except (ArithmeticError, ValueError, np.linalg.LinAlgError):
                    om = np.array([alpha, 1 - alpha])
                    continue
                if cand[1] > val + 1e-15:
                    now, W, alpha, om = cand, pred, f, o
                    ok = True
                    break
                om = np.array([alpha, 1 - alpha])
            if ok:
                break
        if not ok:
            break
    return now[0], W, om, alpha


def initial_plan(p, v, W, om, alpha):
    Q = 10**15
    p0 = round(float(alpha) * Q)
    alpha = p0 / Q
    p1 = z.quantize(p, W)
    n = p["numerator"] // Q
    Y = W.copy()
    for row, (_, records) in zip(Y, p1["phases"], strict=True):
        for ids, nums in zip(z.G, records, strict=True):
            row[ids] = np.array([x / s.F for x in nums])
    om = np.array([alpha, 1 - alpha])
    for it in range(6):
        v, val, g, H = z.balance(v, Y, om)
        print("rate", n, val, flush=True)
        correction = floor((val - 1 - 1.52e-12) * Q / 97.8)
        if not correction:
            break
        n += correction
        z.K = z.reprice(n / Q)
    else:
        raise ArithmeticError("rounding")
    for it in range(6):
        val, g, H = z.get(v, Y, om)
        step = solve(H[: z.N, : z.N], -g[: z.N], assume_a="sym")
        print("solve", it, float(val), max(abs(step)), flush=True)
        v += step
        if max(abs(step)) < 3e-15:
            break
    x, u = z.K.prices(v)
    p1.update(
        numerator=n * Q,
        x=[round(a * 1e18) * 10**12 for a in x],
        u=[round(a * 1e18) * 10**12 for a in u],
        phases=[[n, r] for n, (_, r) in zip((p0, Q - p0), p1["phases"])],
    )
    assert p1["numerator"] > p["numerator"] and val > 1 + 1.42e-12
    return p1


def expand(p):
    opt = deepcopy(p)
    between = []
    for i, q in enumerate(p["policies"]):
        vals = EXTRA.get(i, [])
        if not vals:
            continue
        n = len(q)
        L = len(vals)
        support = opt["policies"][i]
        support[0][0] -= L * 10**20
        assert support[0][0] > 0
        for action in vals:
            assert action[0] >= 0 if q[0][1] >= 0 else action[0] == -1
            assert all(action != r[1:] for r in q)
            support.append([10**20, *action])
        between.append((i, n, len(support)))
    assert len({tuple(map(tuple, seq)) for seq in opt["policies"]}) == len(
        p["policies"]
    )
    for (mass, prob), (a, rows) in zip(opt["phases"], p["phases"], strict=True):
        it = iter(rows)
        prob.clear()
        for j, q in enumerate(p["policies"]):
            vec = [s.F] if len(q) == 1 else list(next(it))
            if len(q) + len(EXTRA.get(j, [])) > 1:
                prob.append(vec + [0] * len(EXTRA.get(j, [])))
        assert list(it) == []
    print("more", between, flush=True)
    return opt


def vectors(q):
    v = z.initialise(q)
    W = []
    for a, seq in q["phases"]:
        y = z.Y.copy()
        for ids, ns in zip(z.G, seq, strict=True):
            y[ids] = [n / s.F for n in ns]
        W.append(y)
    A = np.array([m for m, seq in q["phases"]], float)
    return v, np.array(W), A / A.sum()


def finish(p, q, v, W, om, bias, cut):
    alpha = round(bias * 10**15)
    om = np.array([alpha, 10**15 - alpha]) / 1e15
    P = deepcopy(q)
    P["numerator"] = cut * 10**15
    rec = [[], []]
    for i, acts in enumerate(q["policies"]):
        n0 = len(p["policies"][i])
        n = len(acts)
        slices = W[
            :, sum(map(len, q["policies"][:i])) : sum(map(len, q["policies"][: i + 1]))
        ]
        assert abs(slices.sum(1) - 1).max() < 1e-10
        nums = np.rint(slices * 10**15).astype(np.int64)
        for r in nums:
            r[r.argmax()] += 10**15 - r.sum()
        idx = [j for j in range(n) if j < n0 or max(nums[:, j]) > 0]
        menu = deepcopy(p["policies"][i])
        for j in idx[n0:]:
            act = [(10**20), *acts[j][1:]]
            menu.append(act)
            menu[0][0] -= act[0]
        P["policies"][i] = menu
        if len(idx) > 1:
            for k, r in enumerate(nums):
                rec[k].append([int(r[j]) * 10**27 for j in idx])
        if len(menu) > n0:
            print(
                "new action",
                i,
                "how many",
                len(menu) - n0,
                "new",
                [(acts[j][1:], nums[:, j].tolist()) for j in idx[n0:]],
                flush=True,
            )
    P["phases"] = [
        [v, seq] for v, seq in zip((alpha, 10**15 - alpha), rec, strict=True)
    ]
    _, Y, o1 = vectors(P)
    assert abs(o1 - om).max() < 1.0e-15
    v = v.copy()
    for it in range(9):
        val, g, H = z.get(v, Y, om)
        step = solve(H[: z.N, : z.N], -g[: z.N], assume_a="sym")
        print("root", it, cut, float(val), max(abs(step)), flush=True)
        v += step
        if max(abs(step)) < 4e-15:
            break
    x, u = z.K.prices(v)
    P.update(
        x=[round(a * 1e18) * 10**12 for a in x], u=[round(a * 1e18) * 10**12 for a in u]
    )
    if val <= 1:
        raise ValueError("numerical fit fell below the target")
    print("final floating score", val, flush=True)
    return P


def run(folder, stage, prior, target):
    q = expand(prior) if stage == "expanded" else prior
    key = fingerprint(q, target)
    dest = folder / (stage + ".json")
    receipt = folder / (stage + ".receipt")
    if receipt.is_file():
        r = read(receipt)
        if r != {"input": key, "output": digest(dest)}:
            raise ValueError("changed inputs or output at " + stage)
        print("verified and reused", stage, r["output"], flush=True)
        return read(dest)
    P = vectors(q)
    fitted = optimize(
        P,
        P[2][0],
        folder / (stage + ".checkpoint"),
        key,
        26 if stage == "phase" else 28,
    )
    if stage == "phase":
        result = initial_plan(q, *fitted)
    else:
        result = finish(prior, q, *fitted, target)
    s.write_new(dest, result)
    s.write_new(receipt, {"input": key, "output": digest(dest)})
    print("saved", stage, result["numerator"], digest(dest), flush=True)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--through", choices=("phase", "expanded"), default="expanded")
    parser.add_argument(
        "--target",
        type=int,
        default=3258852129544913,
        help="second-stage threshold in units of 10^-15",
    )
    args = parser.parse_args()
    args.directory.mkdir(parents=True, exist_ok=True)
    base = read(ROOT / "recombined-plan.json")
    first = run(args.directory, "phase", base, None)
    if args.through == "expanded":
        run(args.directory, "expanded", first, args.target)


if __name__ == "__main__":
    main()
