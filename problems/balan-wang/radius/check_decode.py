"""Check a per-channel estimate by exhaustive rational (m+1)-row contacts.

This checker imports neither the decoder nor the sign or block checkers.
It verifies the bound on the signal error for every admissible input.
"""

import argparse
import json
from fractions import Fraction as Q
from itertools import combinations, product
from math import isqrt, lcm
from pathlib import Path


def need(ok, label):
    if not ok:
        raise ValueError(label)


def rational(z):
    need(type(z) in (int, str), "integer or rational string")
    return Q(z)


def determinant(rows):
    if not rows:
        return 1
    return sum(
        (-1) ** i * t * determinant([r[:i] + r[i + 1 :] for r in rows[1:]])
        for i, t in enumerate(rows[0])
    )


def transpose_cofactors(rows):
    m = len(rows)
    return [
        [
            (-1) ** (i + j)
            * determinant([r[:j] + r[j + 1 :] for r in rows[:i] + rows[i + 1 :]])
            for i in range(m)
        ]
        for j in range(m)
    ]


def multiply(a, b):
    return tuple(sum(v * w for v, w in zip(r, b, strict=True)) for r in a)


def norm(v):
    return sum(z * z for z in v)


def load(rec):
    need(type(rec) is dict and rec["format"] == "bw-peak-recovery-v1", "format")
    obs = rec["observation"]
    need(
        type(obs) is dict
        and obs["format"] in ["bw-observation-v1", "bw-peak-observation-v1"],
        "observation",
    )
    x = obs["rows"]
    need(type(x) is list and len(x) in [3, 5, 7], "size")
    m = (len(x) + 1) // 2
    need(
        all(
            type(r) is list
            and len(r) == m
            and any(r)
            and all(type(v) is int for v in r)
            for r in x
        ),
        "directions",
    )
    scale = rec["scale"]
    need(type(scale) is int and scale == 10**12, "scale")
    h = []
    for r in x:
        z = norm(r) * scale**2
        p = isqrt(z)
        h.append(p if p * p == z else p + 1)
    need(type(obs["data"]) is list and len(obs["data"]) == len(x), "data")
    b = [abs(rational(t)) for t in obs["data"]]
    d = lcm(*(z.denominator for z in b))
    need(type(rec["estimate"]) is list and len(rec["estimate"]) == m, "dimension")
    return (
        x,
        h,
        [int(y * d) for y in b],
        d,
        scale,
        [rational(v) for v in rec["estimate"]],
    )


def verify(rec):
    x, h, b, d, scale, y = load(rec)
    n, m = len(x), len(y)
    w2 = rational(rec["lower_squared"])
    need(w2 > 0, "positive score")
    bases = {}
    tight = False
    for row_ids in combinations(range(n), m):
        rows = [x[i] for i in row_ids]
        det = determinant(rows)
        need(det != 0, "full spark")
        adj = transpose_cofactors(rows)
        bases[row_ids] = (det, adj)
        for signs in product((-1, 1), repeat=m):
            z = multiply(adj, [h[i] * s for i, s in zip(row_ids, signs, strict=True)])
            slack = (scale * det) ** 2 * w2.denominator - w2.numerator * norm(z)
            need(slack >= 0, "inverse bound")
            tight |= slack == 0
    need(tight, "score was not exact for the rational model")
    masks = [(1,) + s for s in product((1, -1), repeat=n - 1)]
    all_points = {s: set() for s in masks}
    for ids in combinations(range(n), m + 1):
        co = [(-1) ** j * bases[ids[:j] + ids[j + 1 :]][0] for j in range(m + 1)]
        det, adj = bases[ids[:-1]]
        left = [k for k in range(n) if k not in ids]
        for signs in product((-1, 1), repeat=m):
            delta = [h[i] * t for i, t in zip(ids, (1,) + signs, strict=True)]
            den = multiply([co], delta)[0]
            if den == 0:
                continue
            for s in masks:
                data = [s[i] * b[i] for i in ids]
                num = -multiply([co], data)[0]
                point = multiply(
                    adj,
                    [
                        a * den + v * num
                        for a, v in zip(data[:-1], delta[:-1], strict=True)
                    ],
                )
                factor = det * den
                if any(
                    abs(multiply([x[j]], point)[0] - s[j] * b[j] * factor)
                    > abs(det * num) * h[j]
                    for j in left
                ):
                    continue
                center = tuple(Q(p, d * factor) for p in point)
                error = abs(Q(num * scale, den * d))
                all_points[s].add((center, error))
    count = balls = 0
    for vertices in all_points.values():
        need(vertices, "missing sign region")
        if any(w2 * norm(z) > 4 * r * r for z, r in vertices):
            count += 1
            balls += len(vertices)
            good = any(
                all(
                    w2 * norm([v - sign * u for v, u in zip(y, z, strict=True)])
                    <= r * r
                    for z, r in vertices
                )
                for sign in (-1, 1)
            )
            need(good, "estimate fails a vertex test")
    need(
        type(rec["retained"]) is int
        and type(rec["balls"]) is int
        and (count, balls) == (rec["retained"], rec["balls"]),
        "summary",
    )
    need(count > 0 or norm(y) == 0, "vacant output")
    return f"m={m}, {len(bases)} bases, {len(masks)} signs, {count} retained, {balls} ball constraints"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("files", type=Path, nargs="+")
    for f in parser.parse_args().files:
        print(f, verify(json.loads(f.read_text())), flush=True)
