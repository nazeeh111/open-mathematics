"""Refine using the dual inverse quadratic form and produce direct Rayleigh witnesses."""

import argparse
import json
import math
from pathlib import Path

import numpy as np
from fast import Oracle
from harmonic_search import base, evaluate, initial, integer_ray, raw, save
from scipy.optimize import minimize


def mixture(values, probs):
    if len(probs) == 1:
        return np.ones(1)
    # Optimize the square-root objective on the simplex of accumulated probes.
    scale = max(np.max(values[0]), 1.0e-90)
    z = values / scale

    def cost(q):
        r = np.sqrt(np.maximum(q @ z, 1.0e-40))
        return -sum(r), -0.5 * (z @ (1 / r))

    h = np.ones(len(probs))
    f = minimize(
        cost,
        probs,
        jac=True,
        method="SLSQP",
        constraints=[{"type": "eq", "fun": lambda q: sum(q) - 1.0, "jac": lambda q: h}],
        bounds=[(0.0, 1.0)] * len(probs),
        options={"ftol": 5.0e-14, "maxiter": 350},
    )
    q = np.maximum(f.x, 0.0)
    q /= q.sum()
    if not np.isfinite(q).all() or cost(q)[0] > cost(probs)[0]:
        q = probs.copy()
    return q


def optimize(m, oracle, sets, rec):
    modes = rec["options"]["modes"]
    c, f = base(m, modes)
    w = np.array([1.0 if k == 0 else 2.0 for k in modes]) / m
    active = set(rec["masks"])
    cols = len(modes)
    prob = np.zeros(0)
    ge = []
    probes = []
    best = rec["value"]
    lowerw = w.copy()
    for sweep in range(12):
        for step in range(60):
            s, t, v, _ = evaluate(m, modes, sorted(active), w)
            i = t.argmin()
            x = np.linalg.solve(f[s[i]], v[i])
            z = x[:cols] ** 2
            z[m % 2 :] += x[cols:] ** 2
            ge.append(z)
            probes.append((s[i], x))
            prob = np.r_[prob, 0.0] if len(prob) else np.ones(1)
            values = np.array(ge)
            prob = mixture(values, prob)
            alpha = np.sqrt(prob @ values)
            if not (alpha > 0).all():
                raise ArithmeticError("zero dual column")
            w = alpha / sum(alpha)
            ceiling = 1.0 / sum(alpha) ** 2
            if t[i] >= ceiling * (1 - 1.0e-9):
                break
        masks = oracle.screen(c @ w, sets, keep=32)
        _, vlow, _, _ = evaluate(m, modes, masks, w)
        low = float(min(vlow))
        if low > best:
            best = low
            lowerw = w.copy()
        print(
            "refined",
            m,
            modes,
            sweep,
            step,
            f"{math.sqrt(best):.14g}",
            f"{math.sqrt(ceiling):.14g}",
            flush=True,
        )
        if best >= ceiling * (1 - 1.0e-8) or set(masks) <= active:
            break
        active.update(masks)
    rays = []
    weights = []
    for q, (idx, x) in zip(prob, probes, strict=True):
        if q <= 1.0e-14:
            continue
        y = np.linalg.solve(f[idx].T, x / np.r_[w, w[m % 2 :]])
        weights.append(q * np.dot(y, y))
        rays.append(integer_ray(m, idx, y / np.linalg.norm(y)))
    dual = [
        [max(1, int(round(1e15 * p))), y]
        for p, y in zip(np.array(weights) / sum(weights), rays, strict=True)
    ]
    return {
        "options": rec["options"],
        "value": best,
        "upper": ceiling,
        "weights": [max(1, int(round(1.0e15 * a))) for a in lowerw],
        "cuts": dual,
    }


def refine(m, oracle, dest):
    sets = oracle.sets(m)
    records = initial(m, oracle, sets, dest / f"first-{m}")
    dual = [raw(m, x) for x in records]
    best = max(r["value"] for r in records)
    primal = None
    for j, r in sorted(enumerate(records), key=lambda p: -p[1]["value"]):
        if r["plain"] < best * (1 - 1e-8):
            continue
        path = dest / f"inverse-{m}-{j}.json"
        if path.exists():
            z = json.loads(path.read_bytes())
            if z["options"] != r["options"]:
                raise ValueError("settings mismatch")
            b, _ = base(m, z["options"]["modes"])
            if len(z["weights"]) != b.shape[1] or any(
                type(v) is not int or v <= 0 for v in z["weights"]
            ):
                raise ValueError("checkpoint weights")
            w = np.array(z["weights"]) / sum(z["weights"])
            chk = oracle.screen(b @ w, sets)
            val = min(evaluate(m, z["options"]["modes"], chk, w)[1])
            if not math.isclose(val, z["value"], rel_tol=0.0, abs_tol=1.0e-14):
                raise ValueError("checkpoint lower replay")
        else:
            z = optimize(m, oracle, sets, r)
            save(path, z)
        dual[j]["cuts"] = z["cuts"]
        if z["value"] >= best:
            best = z["value"]
            primal = {"modes": z["options"]["modes"], "weights": z["weights"]}
    if not primal:
        raise ArithmeticError("no feasible candidate")
    print("proposal", m, math.sqrt(best), primal, flush=True)
    save(
        dest / f"dual-{m}.json", {"m": m, "best": best, "primal": primal, "dual": dual}
    )


if __name__ == "__main__":
    pa = argparse.ArgumentParser(description=__doc__)
    pa.add_argument("m", nargs="+", type=int, choices=range(6, 17))
    pa.add_argument("--dir", type=Path, required=True)
    pa.add_argument("--library", type=Path, default=Path(__file__).with_name("scan.so"))
    a = pa.parse_args()
    oracle = Oracle(a.library)
    for m in a.m:
        refine(m, oracle, a.dir)
