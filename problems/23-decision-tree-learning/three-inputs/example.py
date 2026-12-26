"""Reproduce the ordinary decision tree and all depths of the interactive example."""
from collections import Counter
from fractions import Fraction
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent/"code"))
from learner import learn
from core import require, shape
from families_test import layer


def pack(t):
    if type(t) is bool:
        return str(int(t))
    i, a, b = t
    return chr(96+i.bit_length())+pack(a)+pack(b)


def truncate(t, depth):
    if type(t) is bool:
        return t
    if not depth:
        return False
    i, a, b = t
    return i, truncate(a, depth-1), truncate(b, depth-1)


def audit():
    n, bound, f = layer(4, 4, (3, 6, lambda x: x.bit_count() >= 2))
    t, r = learn(n, bound, Fraction(1, 64), f, k=4)
    small, r2 = learn(n, bound, Fraction(1, 8), f, k=4, trim=True)
    require(r2["compiler"]["cutoff"] == 10 and small == truncate(t, 10))
    require(shape(t)["leaves"] == 416 and r["oracle"]["membership"] == 5846)
    counts = Counter()
    for x in range(1 << n):
        leaf, d = t, 0
        while type(leaf) is not bool:
            bit, a, b = leaf
            leaf, d = (b if x & bit else a), d+1
        require(leaf == f(x))
        counts[d, leaf] += 1
    rows = []
    for cut in range(shape(t)["depth"]+1):
        wrong = sum(c for (d, value), c in counts.items() if d > cut and value)
        open_mass = sum(c for (d, value), c in counts.items() if d > cut)
        rows.append([cut, shape(truncate(t, cut))["leaves"], wrong, open_mass])
    require(rows[10] == [10, 264, 1792, 3584])
    return dict(order="a-p for bits 0-15, then zero and one subtrees",
                tree=pack(t), columns=["depth", "leaves", "wrong", "unfinished"], rows=rows)


if __name__ == "__main__":
    print(json.dumps(audit(), indent=2))
