"""Finite implementation of Sections 2 and 3. Python 3.10 or newer.

learn() and explain() take a label oracle and public integer parameters.
No target representation is accepted. The deterministic query planner
and Walsh decoder are shared with the width paper in this repository.
"""
from collections import Counter
from functools import cache
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "quadratic" / "code"))
from nonadaptive import bits, spectrum  # noqa: E402


def restrict(terms, fixed, values):
    cm = Counter()
    for s, a in terms:
        cm[s & ~fixed] += -a if (s & fixed & values).bit_count() % 2 else a
    return tuple(sorted((s, a) for s, a in cm.items() if a))


def constant(terms):
    if len(terms) != 1 or terms[0][0]:
        return None
    if abs(terms[0][1]) != 1:
        raise ArithmeticError("not a sign")
    return int(terms[0][1] < 0)


def influence(terms, n):
    weights = [0]*n
    for s, a in terms:
        for i in bits(s):
            weights[i] += a*a
    return weights


def evaluate(terms, word):
    sign = sum(-a if (s & word).bit_count() % 2 else a for s, a in terms)
    if abs(sign) != 1:
        raise ArithmeticError("failed to recover a sign")
    return int(sign < 0)


def run(tree, word):
    while isinstance(tree, tuple):
        tree = tree[1+((word >> tree[0]) & 1)]
    if tree not in (0, 1):
        raise ValueError("missing tree")
    return tree


def shape(tree):
    if not isinstance(tree, tuple):
        return 0, 1
    l, m = shape(tree[1])
    r, n = shape(tree[2])
    return 1+max(l, r), m+n


def search(terms, n, depth, top, tail):
    """Exact search at the cut. A returned tree is sound without the promise."""
    d = depth-top
    if not 0 <= tail <= d <= depth <= n:
        raise ValueError("invalid depth budgets")
    counts = Counter()

    @cache
    def build(fixed, values, permitted):
        level = fixed.bit_count()
        current = restrict(terms, fixed, values)
        leaf = constant(current)
        if leaf is not None:
            counts["constant"] += 1
            return leaf
        if level == depth:
            counts["out_of_depth"] += 1
            return None
        if level == top and tail < d:
            large = sum(1 << i for i, x in enumerate(influence(current, n)) if 2*x > 1)
            if large.bit_count() != d:
                counts["rejected_cut"] += 1
                return None
            permitted = large
            counts["accepted_cut"] += 1
        if level < top:
            mode = "top"
        elif level < depth-tail:
            mode = "guided"
        else:
            mode = "free"
            permitted = None
        counts[mode] += 1
        candidates = ((1 << n)-1 if permitted is None else permitted) & ~fixed
        for i in bits(candidates):
            bit = 1 << i
            z = build(fixed | bit, values, permitted)
            if z is not None:
                o = build(fixed | bit, values | bit, permitted)
                if o is not None:
                    return i, z, o
        return None

    result = build(0, 0, None)
    counts["states"] = build.cache_info().misses
    build.cache_clear()
    return result, dict(sorted(counts.items()))


def learn(n, depth, a, k, oracle, promise="either"):
    terms = spectrum(n, depth, oracle)
    d = depth-a
    if not 0 <= a < depth <= n or not 0 <= k <= depth:
        raise ValueError("unsupported parameters")
    logs = {}
    for key, cut, tail in (
        ("minimum", a, min(d, k+a+(d-1).bit_length()+2)),
        ("total", 0, min(depth, k+2)),
    ):
        if promise not in (key, "either"):
            continue
        tree, log = search(terms, n, depth, cut, tail)
        logs[key] = log
        if tree is not None:
            return tree, logs
    return None, logs


def local(terms, n, depth, k, anchor):
    label = evaluate(terms, anchor)
    forced = sum(1 << i for i in range(n)
                 if evaluate(terms, anchor ^ (1 << i)) != label)
    missing = depth-forced.bit_count()
    if missing < 0 or missing > 3*k:
        return None
    other = list(bits(((1 << n)-1) ^ forced))
    for size in range(missing+1):
        for subset in combinations(other, size):
            pins = forced | sum(1 << i for i in subset)
            if constant(restrict(terms, pins, anchor)) == label:
                return pins
    return None


def explain(n, depth, k, anchor, oracle):
    return local(spectrum(n, depth, oracle), n, depth, k, anchor)
