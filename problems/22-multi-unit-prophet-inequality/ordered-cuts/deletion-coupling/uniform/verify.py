"""Replay the uniform deletion obstructions by enumerating decision words."""

import json
from fractions import Fraction as Q
from itertools import combinations
from math import comb
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).resolve().parent
BETA = run_path(str(HERE.parents[2] / "extremal/beta-potentials/verify.py"))
GAPS = {8: Q("0.0000183326"), 9: Q("0.0000198072"),
        10: Q("0.0000143945"), 11: Q("0.0000049317")}


def cut(word, comparator, q, n):
    selections = sum(a < b for a, b in zip(word, comparator))
    rejections = sum(a < b for a, b in zip(
        (a for a in range(n) if a not in word),
        (b for b in range(n) if b not in comparator),
    ))
    return len(word) * q + (1 - q) * selections + q * rejections


def verify(record):
    k, n = record["k"], record["n"]
    potential = record["potential"]
    if (potential["k"], potential["m"]) != (k, n - k):
        raise ValueError("long potential belongs to a different game")

    points = []
    for short, q, word, weight in record["atoms"]:
        q, weight = Q(q), Q(weight)
        if short not in (0, 1) or not 0 < q <= 1 or weight <= 0:
            raise ValueError("invalid dual atom")
        length = n - short
        p = tuple(i for i, bit in enumerate(word) if bit == "1")
        if len(word) != length or len(p) != k or set(word) - {"0", "1"}:
            raise ValueError("invalid comparator")
        benchmark = sum(
            min(k, j) * comb(length, j) * q**j * (1 - q)**(length - j)
            for j in range(length + 1)
        )
        points.append((short, q, p, weight, benchmark))
    if sum(point[3] for point in points) != 1:
        raise ValueError("invalid dual normalization")

    maximum = oscillation = Q(0)
    for word in combinations(range(n), k):
        projections = [
            tuple(i - (i > rejection) for i in word)
            for rejection in range(n) if rejection not in word
        ]
        original = sum(
            weight * cut(word, p, q, n) / benchmark
            for short, q, p, weight, benchmark in points if not short
        )
        projected = [
            sum(weight * cut(v, p, q, n - 1) / benchmark
                for short, q, p, weight, benchmark in points if short)
            for v in projections
        ]
        maximum = max(maximum, original + sum(projected) / (n - k))
        oscillation = max(oscillation, max(projected) - min(projected))

    lower, _ = BETA["bounds"](potential)
    if lower - maximum < GAPS[n]:
        raise ValueError("joint bound does not establish the claimed separation")
    if oscillation <= 0:
        raise ValueError("expected a positive score oscillation")
    radius = (lower - maximum) / oscillation
    display = BETA["display"]
    print(f"k={k}, N={n}: joint upper {display(maximum, upward=True)}, "
          f"long lower {display(lower)}, gap at least {display(lower - maximum)}, "
          f"average-TV radius at least {display(radius)}")


def main():
    records = json.loads((HERE / "certificates.json").read_text())
    if [(record["k"], record["n"]) for record in records] != [(2, n) for n in GAPS]:
        raise ValueError("unexpected certificate coverage")
    for record in records:
        verify(record)


if __name__ == "__main__":
    main()
