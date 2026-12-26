"""Small-dimensional minimax amplitude decoder for bounded channel errors.

For integer directions X_i the rational datum b_i represents b_i/||X_i||.
The output is checked independently by check_decode.py before writing.
"""

import argparse
import json
import sys
from fractions import Fraction as Q
from itertools import combinations, product
from math import isqrt, lcm
from pathlib import Path

import channels

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "decoder"))
import recover

SCALE = 10**12


def need(ok, label):
    if not ok:
        raise ValueError(label)


def parse(obs):
    need(
        type(obs) is dict
        and obs.get("format") in ("bw-observation-v1", "bw-peak-observation-v1"),
        "input",
    )
    x = obs["rows"]
    need(type(x) is list and len(x) in (3, 5, 7), "need 3, 5 or 7 rows")
    m = (len(x) + 1) // 2
    need(
        all(
            type(r) is list
            and len(r) == m
            and any(r)
            and all(type(t) is int for t in r)
            for r in x
        ),
        "integer directions",
    )
    raw = obs["data"]
    need(
        type(raw) is list
        and len(raw) == len(x)
        and all(type(t) in (int, str) for t in raw),
        "rational data",
    )
    data = [abs(Q(t)) for t in raw]
    d = lcm(*(t.denominator for t in data))
    b = [int(t * d) for t in data]
    h = [1 + isqrt(SCALE**2 * sum(t * t for t in r) - 1) for r in x]
    return x, b, d, h


def dot(a, b):
    return sum(i * j for i, j in zip(a, b, strict=True))


def endpoint(xs, signs):
    """Lowest R >= 0 for which |a+bR|<=cR on each unselected row."""
    num, den = 0, 1
    upper = None
    for j, offset, datum, slope, width in xs:
        val = offset - signs[j] * datum
        for v, k in ((val, width - slope), (-val, width + slope)):
            if k > 0:
                if v * den > num * k:
                    num, den = v, k
            elif k == 0:
                if v > 0:
                    return None
            else:
                if v > 0:
                    return None
                if upper is None or (-v) * upper[1] < upper[0] * (-k):
                    upper = (-v, -k)
    if upper is not None and num * upper[1] > upper[0] * den:
        return None
    return num, den


def sites(x, b, d, h):
    """Contact sets of m rows. U = d*x_signal and R = d*r/SCALE."""
    n, m = len(x), len(x[0])
    masks = [(1,) + s for s in product((1, -1), repeat=n - 1)]
    verts = {sign: set() for sign in masks}
    w2 = None
    for block in combinations(range(n), m):
        outside = [i for i in range(n) if i not in block]
        adj, det = channels.inverse([x[i] for i in block])
        if det < 0:
            adj, det = [[-t for t in r] for r in adj], -det
        for eta in product((1, -1), repeat=m):
            rhs = [h[i] * s for i, s in zip(block, eta, strict=True)]
            slope = [dot(r, rhs) for r in adj]
            ratio = Q((SCALE * det) ** 2, dot(slope, slope))
            if w2 is None or ratio < w2:
                w2 = ratio
            linear = [dot(x[k], slope) for k in outside]
            for signs in masks:
                rhs = [b[i] * signs[i] for i in block]
                a = [dot(r, rhs) for r in adj]
                bounds = (
                    (k, dot(x[k], a), det * b[k], v, det * h[k])
                    for k, v in zip(outside, linear, strict=True)
                )
                lo = endpoint(bounds, signs)
                if lo is None:
                    continue
                j, k = lo
                u = tuple(
                    Q(a0 * k + a1 * j, det * k * d)
                    for a0, a1 in zip(a, slope, strict=True)
                )
                radius = Q(SCALE * j, k * d)
                verts[signs].add((radius, u))
    need(all(verts.values()), "contact enumeration")
    return w2, verts


def decode(obs):
    x, b, d, h = parse(obs)
    m = len(x[0])
    w2, verts = sites(x, b, d, h)
    active = [
        s for s, v in verts.items() if any(w2 * dot(u, u) > 4 * r * r for r, u in v)
    ]
    centers = {}
    height = {}
    for s in active:
        direction = 1 if dot(s, active[0]) > 0 else -1
        for r, u in sorted(verts[s]):
            key = len(centers)
            centers[key] = tuple(direction * z for z in u)
            height[key] = dot(u, u) - r * r / w2
    if centers:
        ident = [[Q(int(i == j)) for j in range(m)] for i in range(m)]
        y, _, _ = recover.center(ident, centers, height)
    else:
        y = [Q(0)] * m
    return {
        "format": "bw-peak-recovery-v1",
        "observation": obs,
        "scale": SCALE,
        "lower_squared": str(w2),
        "retained": len(active),
        "balls": len(centers),
        "estimate": list(map(str, y)),
    }


if __name__ == "__main__":
    import check_decode

    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("input", type=Path)
    p.add_argument("output", type=Path)
    args = p.parse_args()
    obs = json.loads(args.input.read_text())
    if obs.get("format") in ("bw-peak-recovery-v1", "bw-recovery-v1"):
        obs = obs["observation"]
    result = decode(obs)
    print(check_decode.verify(result))
    recover.store(args.output, result)
