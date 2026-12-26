"""Make and verify an ambiguous datum attaining the rational decoder bound."""

import argparse
import json
from fractions import Fraction as Q
from itertools import combinations, product
from math import isqrt
from pathlib import Path

import channels
import check_decode
import decode
import recover

BASE = Path(__file__).resolve().parent
LEVEL = Q(1, 32)


def solve(rows, data):
    u, d = channels.inverse(rows)
    return [Q(decode.dot(r, data), d) for r in u]


def witness(rows):
    n, m = len(rows), len(rows[0])
    h = [
        Q(1 + isqrt(decode.SCALE**2 * decode.dot(r, r) - 1), decode.SCALE) for r in rows
    ]
    best = None
    for b in combinations(range(n), m):
        mat = [rows[i] for i in b]
        for signs in product((-1, 1), repeat=m):
            u = solve(mat, [h[i] * s for i, s in zip(b, signs, strict=True)])
            val = decode.dot(u, u)
            if best is None or val > best[0]:
                best = val, b, u
    _, b, u = best
    rest = [row for i, row in enumerate(rows) if i not in b]
    v = solve(rest + [rows[b[0]]], [0] * (m - 1) + [1])
    size = max(map(abs, v))
    return b, u, [t / size for t in v]


def midpoint_data(rows, ids, u, v):
    return [
        str(abs(decode.dot(row, v if i in ids else [LEVEL * l for l in u])))
        for i, row in enumerate(rows)
    ]


def simulate(rows):
    b = midpoint_data(rows, *witness(rows))
    obs = {"format": "bw-peak-observation-v1", "rows": rows, "data": b}
    return decode.decode(obs)


def compare(record):
    x, h, b, d, H, y = check_decode.load(record)
    ids, u, v = witness(x)
    w = Q(record["lower_squared"])
    need = check_decode.need
    need(
        record["observation"]["data"] == midpoint_data(x, ids, u, v),
        "original midpoint data",
    )
    print(check_decode.verify(record), flush=True)
    need(w * check_decode.norm(u) == 1, "worst corner")
    need(y == v or y == [-t for t in v], "certified midpoint")
    for sign in (1, -1):
        signal = [a + sign * LEVEL * t for a, t in zip(v, u, strict=True)]
        err = [
            abs(abs(decode.dot(row, signal)) - Q(datum, d))
            for row, datum in zip(x, b, strict=True)
        ]
        effective = max(t * H / c for t, c in zip(err, h, strict=True))
        actual2 = max(t * t / check_decode.norm(r) for t, r in zip(err, x, strict=True))
        err2 = min(
            check_decode.norm([a - s * t for a, t in zip(signal, y, strict=True)])
            for s in (1, -1)
        )
        need(effective == LEVEL and w * err2 == LEVEL**2, "exact gain")
        need(LEVEL**2 <= actual2 <= (1 + Q(1, H)) ** 2 * LEVEL**2, "original noise")
        need(4 * actual2 < w * check_decode.norm(signal), "threshold")
    print(
        "worst block",
        ids,
        "reconstruction error squared",
        str(LEVEL**2 / w),
        flush=True,
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument(
        "--write", type=Path, help="new output path, existing files compared"
    )
    args = p.parse_args()
    rows = channels.read(BASE / "unit-direction.json")
    if args.write:
        rec = simulate(rows)
        compare(rec)
        recover.store(args.write, rec)
    else:
        rec = json.loads((BASE / "midpoint.json").read_text())
        check_decode.need(rec["observation"]["rows"] == rows, "rounded optimizer")
        compare(rec)
