"""Independent components after layer five.

S_i adds the adjacent alternative to a chain. T_i adds the two alternatives
from successive changes at levels i and i+1. Levels here count zeroes.
"""
from itertools import combinations, product
from pathlib import Path

import merging
from check import read_network
from partition import constrain
from projections import apply, matchings, read, require, sorts
from selection import Selection
from suffix import chain, outputs, relabel, window

ROOT = Path(__file__).resolve().parent
GRIDS = {
    "NineA": (9, "T3", "T3"),
    "NineB": (9, "T3", "T5"),
    "NineC": (9, "T4", "T3"),
    "NineD": (9, "T4", "T4"),
    "EightA": (8, "S3", "T4"),
    "EightB": (8, "S4", "T4"),
    "EightC": (8, "S3", "T6"),
    "EightD": (8, "S4", "T3 T6"),
    "SevenA": (7, "S3", "T5"),
}
SPLITS = {"Split13": (1, 2), "Split12": (2, 2)}
CASES = ("Middle7", "Divide11") + tuple(GRIDS) + tuple(SPLITS)


def shape(n, patterns):
    initial = [(1 << n)-(1 << k) for k in range(n+1)]
    X = set(initial)
    for name in patterns.split():
        kind = name[0]
        k = int(name[1:])
        require(kind in "ST" and 1 <= k < n-(kind == "T"), "invalid pattern")
        X.add(initial[k] ^ (3 << (k-1)))
        if kind == "T":
            X.add(initial[k+1] ^ (5 << (k-1)))
    return X


def instance(name):
    if name in SPLITS:
        parts = SPLITS[name]
        k = sum(parts)
        domain = {x | (y << k) for x in merging.words(parts) for y in shape(16-k, "T5")}
        require(len(domain) == {3: 96, 4: 135}[k], "bad three-list test")
        return merging.build(16, 5, domain)
    if name in GRIDS:
        a, left, right = GRIDS[name]
        domain = {x | (y << a) for x in shape(a, left) for y in shape(18-a, right)}
        return merging.build(18, 5, domain)
    require(name in ("Middle7", "Divide11"), "unknown component test")
    center = name == "Middle7"
    n = 7 if center else 11
    first = tuple((i, i+1) for i in range(0, n-1, 2))
    domain = outputs(n, (first,))
    order = chain(domain, n)
    levels = (3, 4) if center else (5,)
    tests = {x for x in relabel(domain, order) if n-x.bit_count() in levels}
    f = Selection(n, 4, paired=False)
    if not center:
        for (t, i, j), gate in f.gates.items():
            if t == f.d-1 and not i < 5 <= j:
                f.add(-gate)
    for x in sorted(tests, key=lambda x: (window(x, n)[1]-window(x, n)[0], x)):
        if center:
            f.constrain(x, 3)
        else:
            constrain(f, x, 5)
    return f, order, len(tests)


def changes(n, X):
    return {k for k in range(1, n) if sum(n-x.bit_count() == k for x in X) > 1}


def check_choices():
    # Variation at neither k-1 nor k fixes old rank k. If both adjacent
    # levels k-2 and k are fixed, ranks k-1 and k are fixed as a block.
    def possible(n, rank, active, depth):
        lo = max(i for i in range(rank) if i not in active)
        hi = min(i for i in range(rank, n+1) if i not in active)
        return hi-lo > 1+depth

    for n in (7, 8, 9, 10):
        for mask in range(1 << (n-1)):
            V = {i+1 for i in range(n-1) if mask >> i & 1}
            pairs = {i for i in V if i+1 in V}
            if n <= 8:
                if possible(n, 4, V, 0):
                    require(V & {3, 4}, "missing single change")
            if n == 9 and possible(n, 5, V, 1):
                require(pairs & {3, 4, 5}, "missing central step")
            if n == 10 and all(possible(n, k, V, 1) for k in (5, 6)):
                require(pairs & {4, 5} or (5 not in V and {3, 6} <= pairs),
                        "missing pair of steps")


def chains(n, Y):
    """Orders of the positions in which zeroes are introduced."""
    def visit(x, order):
        if not x:
            yield order
        for i in range(n):
            if x >> i & 1 and x ^ (1 << i) in Y:
                yield from visit(x ^ (1 << i), order+(i,))
    yield from visit((1 << n)-1, ())


def controls():
    # Directly look for the asserted chain patterns on every two-layer
    # image at widths three through five, and the three-layer images on four.
    for n, length in ((3, 2), (4, 2), (5, 2), (4, 3)):
        seen = set()
        for net in product(matchings(range(n)), repeat=length):
            X = frozenset(outputs(n, net))
            if X in seen:
                continue
            seen.add(X)
            v = changes(n, X)
            missing = {"S"+str(i) for i in v} | {"T"+str(i) for i in v if i+1 in v}
            for order in chains(n, X):
                lifted = relabel(X, order)
                missing = {t for t in missing if not shape(n, t) <= lifted}
                if not missing:
                    break
            require(not missing, f"missing small pattern {missing}")
    check_choices()


def audit():
    controls()
    require(sorts(7, read(7)) and len(read(7)) == 6, "upper bound on seven")
    q = read_network(ROOT/"networks/separate11.txt", 11, 6)
    for zeros in combinations(range(11), 5):
        v = [int(i not in zeros) for i in range(11)]
        require(apply(q, v) == sorted(v), "bad separation on eleven")
    for name in GRIDS:
        f, order, count = instance(name)
        require(count in (126, 130, 144, 150), f"unexpected grid size for {name}")
    for name in SPLITS:
        instance(name)
    print("Component controls, selection, separation and eleven grid tests passed.",
          flush=True)


if __name__ == "__main__":
    audit()
