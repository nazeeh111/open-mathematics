#!/usr/bin/env python3
"""Check the examples and count the comparisons in the specialized tables."""

from collections import Counter
from itertools import combinations, product
import json
from math import comb
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from verify import mask, turn

M = ROOT / "matching"


def read(label):
    return json.loads((M / (label + "-plan.json")).read_bytes())


def digits(v):
    return [(v // (7**j)) % 7 for j in range(5)]


def close(a, b):
    return all(
        (x - y) % 7 in (0, 1, 6) for x, y in zip(digits(a), digits(b), strict=True)
    )


def demo(plan):
    data = plan["refinement"]
    first = plan["atoms"]
    A, D, F = [first[x] for x in "ADF"]
    a = data["additional"]["a"]
    d = data["additional"]["d"]
    assert set(a) == (set(A) - {13364}) | {13358}
    assert set(d) == (set(D) - {10219, 16204}) | {12277, 15910}
    for leaf, letter in [(a, "H"), (d, "V")]:
        y = first[letter]
        pair = next((x, z) for x, z in product(leaf, y) if close(x, z))
        assert close(*map(turn, pair))
        print("lost comparison against", letter, pair)
    for z in (a + d + F, A + D + F):
        assert len(z) == 367 and all(not close(i, j) for i, j in combinations(z, 2))
    assert [Counter(mask(turn(x)) for x in seq) for seq in (a, d)] == [
        {2: 1, 3: 18},
        {1: 6, 2: 2, 3: 18},
    ]
    s = data["nodes"]
    # In the width-two B list, changing A everywhere would make
    # HA' and A'V overlap in the confusability graph.
    basic = data["roots"][1]["B"]
    spell = {s[i] + s[j] for i, j in s[basic]}
    assert {"HA", "AV"} <= spell
    p, q = (13065, 1192), (13358, 15996)
    assert p[0] in first["H"] and p[1] in a
    assert q[0] in a and q[1] in first["V"]
    for x, y in zip(p, q, strict=True):
        assert close(x, y) and close(turn(x), turn(y))
    assert q[0] not in A and p != q
    print("global replacement fails for B", p, q)
    root = data["roots"][1]["F"]
    assert sorted("".join((s[i], s[j])) for i, j in s[root]) == [
        "FF",
        "aa",
        "ad",
        "da",
        "dd",
    ]
    for group, count in [(A + D, 824), (a + d, 860)]:
        # Every constituent is a full 5-letter word. An identical
        # singleton parity in the two factors gives even parity.
        hits = {u: mask(turn(u)) for u in group + F}
        words = {(u, v) for L in (group, F) for u in L for v in L}
        assert len(words) == 105709
        assert all(hits.values())
        q = sum((hits[x] & hits[y]) == 0 for x, y in words)
        assert q == count
        print("width two, F", len(words), "odd only", q)


def profile(old, plan):
    data = plan["refinement"]
    leaves = {**plan["atoms"], **data["additional"]}
    length = {-i: i for i in range(1, 10)}
    pairs = 0
    rows = data["nodes"]
    for i, node in enumerate(rows):
        if isinstance(node, str):
            length[i] = 1
            assert node in leaves
            continue
        ((a, b),) = {(length[x], length[y]) for x, y in node}
        length[i] = a + b
        pairs += comb(len(node), 2)
    freq = Counter(length[i] for i in range(len(rows)))
    candidates = sum(comb(n, 2) for n in freq.values())
    assert all(rows[i] == s for s, i in data["roots"][0].items())
    step = {x for x, y in plan.items() if y != old.get(x)}
    assert (plan["numerator"] - old["numerator"]) * 100 * 3**99 > 10**30
    return (
        len(rows),
        sum(len(q) for q in rows if type(q) is list),
        pairs,
        candidates,
        step,
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    initial = read("prices")
    demo(read("branches"))
    changed = {"refinement", "numerator", "u", "x"}
    for name, expected in [
        ("branches", (127, 410, 644, 906, changed)),
        ("shapes", (217, 735, 1171, 3570, changed)),
        ("products", (162, 509, 784, 1661, changed | {"left", "tags", "policies"})),
    ]:
        plan = read(name)
        assert profile(initial, plan) == expected
        print(name, *expected[:4])
    print("PASS plan changes, example, two failure controls and node census")
