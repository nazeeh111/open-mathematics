"""Refine integer directions for channel robustness inside a determinant sign class.

A smooth optimization proposes rows. The returned checkpoint must pass
the independent integer checks for both criteria, also when resuming.
"""

import argparse
import json
import os
import sys
from itertools import combinations
from pathlib import Path

import channels
import numpy as np
from channels import need
from scipy.optimize import minimize
from verify_refined import verify_class

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "design"))
import certify


def unit(a):
    r = np.linalg.norm(a, axis=1)
    need(np.isfinite(r).all() and min(r) > 0, "invalid row norms")
    return a / r[:, None]


def chart(rows):
    n, m = len(rows), len(rows[0])
    need(n == 2 * m - 1 and m >= 2, "expected critical dimensions")
    minor = channels.ordered_minors(rows, m)
    allsets = list(combinations(range(n), m))
    pairs = [
        (s, x) for s in allsets if (x := channels.sign_corner(s, minor, n)) is not None
    ]
    indices = np.array([a for a, _ in pairs])
    data = np.array([b for _, b in pairs], dtype=float)
    return np.array(allsets), indices, data, minor


def evaluate(a, active, s, orientation, gradient=False):
    b = a[active]
    inv = np.linalg.inv(b)
    x = np.einsum("ijk,ik->ij", inv, s)
    t = 1 / np.linalg.norm(x, axis=1)
    sig = np.linalg.slogdet(b)[0] * orientation
    if not gradient:
        return t * sig
    u = t[:, None] * x
    left = np.einsum("ijk,ij->ik", inv, u) * (sig * t)[:, None]
    return t * sig, left[:, :, None] * u[:, None, :]


def improve(rows, steps, rounds):
    allsets, active, s, minor = chart(rows)
    a = unit(np.array(rows, dtype=float))
    n, m = a.shape
    ids = np.tril_indices(n, m=m)
    a = a @ np.linalg.qr(a[:m].T)[0]
    a[np.triu_indices(n, k=1, m=m)] = 0
    orientation = np.linalg.slogdet(a[active])[0]
    low = evaluate(a, active, s, orientation)
    start = float(low.min())
    print(m, len(allsets), "blocks,", len(s), "retained, start", start, flush=True)
    best = a.copy()
    score = start
    work = set(np.argsort(low)[: min(len(s), 2 * n * m)].tolist())

    def reconstruct(z):
        raw = np.zeros_like(a)
        raw[ids] = z[:-1]
        return unit(raw), np.linalg.norm(raw, axis=1)

    for turn in range(rounds):
        sub = sorted(work)
        cache = {}
        bases = active[sub]

        def cons(z, bases=bases, sub=sub, cache=cache):
            if "z" not in cache or not np.array_equal(cache["z"], z):
                b, length = reconstruct(z)
                val, jac = evaluate(b, bases, s[sub], orientation[sub], True)
                jac -= b[bases] * np.sum(jac * b[bases], axis=2, keepdims=True)
                jac /= length[bases, None]
                g = np.zeros((len(bases), n, m))
                g[np.arange(len(bases))[:, None], bases] = jac
                cache.update(
                    z=z.copy(),
                    v=val - z[-1],
                    g=np.c_[g[:, ids[0], ids[1]], -np.ones(len(val))],
                )
            return cache

        out = minimize(
            lambda z: -z[-1],
            np.r_[best[ids], score],
            method="SLSQP",
            jac=lambda z: np.r_[np.zeros(len(z) - 1), -1.0],
            constraints=[
                {
                    "type": "ineq",
                    "fun": lambda z: cons(z)["v"],
                    "jac": lambda z: cons(z)["g"],
                }
            ],
            options={"ftol": 1.0e-13, "maxiter": steps},
        )
        trial, _ = reconstruct(out.x)
        costs = evaluate(trial, active, s, orientation)
        extra = set(np.flatnonzero(costs < out.x[-1] + 1e-10).tolist()) - work
        initial = best.copy()
        for j in range(18):
            point = unit(initial + 2.0 ** (-j) * (trial - initial))
            value = float(evaluate(point, active, s, orientation).min())
            if value > score:
                best = point
                score = value
                break
        print(
            "pass",
            turn + 1,
            "working",
            len(work),
            "add",
            len(extra),
            "proposal",
            score,
            "solver",
            out.status,
            flush=True,
        )
        if not extra:
            break
        work.update(extra)
    dest = np.rint(best * 10**12).astype(np.int64).tolist()
    new = channels.ordered_minors(dest, m)
    need(
        len({(minor[i] * new[i] > 0) for i in minor}) == 1,
        "proposal crossed a determinant boundary",
    )
    return dest, allsets


def certificate(rows, sets):
    # Only the bracket proposal uses the floating-point singular values.
    b = unit(np.array(rows, dtype=float))
    scores = np.linalg.svd(b[sets], compute_uv=False)[:, -1]
    j = int(np.argmin(scores))
    den = 10**12
    lo = int(scores[j] * den)
    rec = {
        "format": "bw-direction-v1",
        "rows": rows,
        "lo": lo,
        "hi": lo + 1,
        "den": den,
        "witness": sets[j].tolist(),
    }
    certify.verify(rec)
    return rec


def run(source, output, steps=100, rounds=6):
    need(steps >= 1 and rounds >= 1, "positive search budget")
    rows = channels.read(source)
    prior = channels.radius(rows, 12)
    need(len(rows) == 2 * len(rows[0]) - 1, "expected critical dimensions")
    cfg = {"version": 2, "start_rows": rows, "steps": steps, "rounds": rounds}
    resume = output.exists()
    if resume:
        record = json.loads(output.read_text())
        need(
            json.dumps(record.get("search"), sort_keys=True)
            == json.dumps(cfg, sort_keys=True),
            "different checkpoint",
        )
        certify.verify(record)
        need(
            record["den"] == 10**12 and record["hi"] == record["lo"] + 1,
            "Euclidean width",
        )
        after = channels.radius(record["rows"], 12)
        need(
            json.dumps(record["channel"], sort_keys=True)
            == json.dumps(after, sort_keys=True),
            "stale channel certificate",
        )
        verify_class(rows, record["rows"])
    else:
        dest, sets = improve(rows, steps, rounds)
        record = certificate(dest, sets)
        after = channels.radius(dest, 12)
        record.update(search=cfg, channel=after)
    need(after["lo"] >= prior["hi"], "no certified increase")
    if not resume:
        output.parent.mkdir(parents=True, exist_ok=True)
        tmp = output.with_suffix(".tmp-" + str(os.getpid()))
        with tmp.open("x") as f:
            f.write(json.dumps(record, indent=2) + "\n")
        try:
            os.link(tmp, output)
        finally:
            tmp.unlink()
    print(
        output,
        "channel",
        prior["hi"],
        "to",
        after["lo"],
        "omega",
        record["lo"],
        "denominator",
        10**12,
        flush=True,
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("source", type=Path)
    p.add_argument("output", type=Path)
    p.add_argument("--steps", type=int, default=100)
    p.add_argument("--rounds", type=int, default=6)
    run(**vars(p.parse_args()))
