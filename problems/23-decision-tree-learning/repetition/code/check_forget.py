"""Finite checks for forget.py. Run python3 -B check_forget.py.

Only this verifier enumerates words. It constructs seed pins from actual
covered edges and uses sets of signed bits for a separate stage recurrence.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import inf
from unittest.mock import patch

import forget as learner


def increasing_tables(n):
    tables = [(0,), (1,)]
    for _ in range(n):
        tables = [a + b for a in tables for b in tables
                  if all(u <= v for u, v in zip(a, b))]
    return tables


def coordinates(n):
    return tuple(1 << i for i in range(n))


def true_primes(n, values):
    full = (1 << n) - 1
    bits = coordinates(n)
    pos = {x for x, b in enumerate(values)
           if b and all(not values[x ^ j] for j in bits if j & x)}
    neg = {full ^ x for x, b in enumerate(values)
           if not b and all(values[x ^ j] for j in bits if not j & x)}
    return pos, neg


def optimum(n, values):
    @lru_cache(None)
    def solve(lo, hi):
        if values[lo] == values[hi]:
            return 1
        return min(solve(lo, hi ^ i) + solve(lo | i, hi)
                   for i in coordinates(n) if (lo ^ hi) & i)

    return solve(0, (1 << n) - 1)


def check_shape(tree, n, *, fresh=True):
    """Every internal occurrence is a different tuple, even for equal subtrees."""
    seen = set()
    leaves = 0
    todo = [(tree, 0)]
    while todo:
        node, used = todo.pop()
        if type(node) is int:
            assert node in (0, 1)
            leaves += 1
            continue
        assert type(node) is tuple and id(node) not in seen
        seen.add(id(node))
        bit, low, high = node
        assert type(bit) is int and 0 < bit < (1 << n)
        assert bit.bit_count() == 1
        if fresh:
            assert not bit & used
        todo.extend(((low, used | bit), (high, used | bit)))
    assert len(seen) + 1 == leaves
    return leaves


def matches(x, face):
    a, b = face
    return a & x == a and not b & x


def assignments(bits, limit):
    for size in range(min(len(bits), limit) + 1):
        for group in combinations(bits, size):
            for signs in product((0, 1), repeat=size):
                ones = sum(i * s for i, s in zip(group, signs))
                yield ones, sum(group) - ones


def literal_seeds(n, g, cache):
    """Enumerate the union of edge subcubes point by point on tiny inputs."""
    bits = coordinates(n)
    covered = {x for x in range(1 << n)
               if any(x & p == p for p in cache.positive)
               or any(not x & q for q in cache.negative)}
    cubes = learner._edges(cache)
    seeds = {}
    for j in bits:
        free = tuple(i for i in bits if i != j)
        low = [x for x in range(1 << n) if not x & j]
        seen = {x for x in low if x in covered and (x | j) in covered
                and any(not x & q for q in cache.negative)
                and any((x | j) & p == p for p in cache.positive)}
        assert seen == {x for x in low if any(matches(x, f) for f in cubes.get(j, []))}
        if not seen:
            continue
        required = set()
        for face in assignments(free, g):
            on_face = [x for x in seen if matches(x, face)]
            if on_face:
                ones = sum(i for i in free if all(i & x for x in on_face))
                zeros = sum(i for i in free if all(not i & x for x in on_face))
                required.add((ones, zeros))
        seeds[j] = tuple(sorted(required))
    return seeds, covered


def signed(face):
    a, b = face
    return frozenset(i if i & a else -i for i in coordinates((a | b).bit_length())
                     if i & (a | b))


def check_table(n, g, values, cache, seeds, labels):
    expected, covered = literal_seeds(n, g, cache)
    assert seeds == expected
    starts = {frozenset()}
    for group in expected.values():
        starts.update(map(signed, group))
    actual = {}
    for face in assignments(coordinates(n), n):
        pins = signed(face)
        if values[0] == values[-1] and pins:
            continue
        if not any(s <= pins and len(pins - s) <= 2 * g + 3 for s in starts):
            continue
        lo, hi = face[0], ((1 << n) - 1) ^ face[1]
        assert lo in covered and hi in covered
        if values[lo] == values[hi]:
            actual[face] = values[lo]
            continue
        actual[face] = None
        x = lo
        for i in coordinates(n):
            if i & (lo ^ hi):
                assert x in covered and (x | i) in covered
                if values[x] != values[x | i]:
                    for pin in pins:
                        assert x ^ abs(pin) in covered
                        assert (x | i) ^ abs(pin) in covered
                    break
                x |= i
    assert actual == labels


def reference_cost(n, g, seeds, labels, *, keep_all=False):
    """Recursive check on small tables. A missing child costs infinity.

    The keep_all control keeps each physical answer, even after several
    comparisons. It may still use a whole comparison list in a single stage.
    """
    table = {signed(f): label for f, label in labels.items()}
    groups = {j: tuple(map(signed, group)) for j, group in seeds.items()}

    @lru_cache(None)
    def solve(face, stages):
        if face not in table:
            return inf
        if table[face] is not None:
            return 1
        if not stages:
            return inf
        best = inf
        for j in coordinates(n):
            if j in face or -j in face:
                continue

            def pair(base):
                return solve(base | {-j}, stages - 1) + solve(base | {j}, stages - 1)

            best = min(best, pair(face))
            for seed in groups.get(j, ()):
                if any(-pin in face for pin in seed):
                    continue
                cost = 0
                prefix = face
                for pin in sorted(seed - face, key=abs):
                    cost += pair(prefix | {-pin})
                    if keep_all:
                        prefix = prefix | {pin}
                if cost >= best:
                    continue
                if keep_all:
                    best = min(best, cost + pair(face | seed))
                else:
                    for size in range(min(len(face), g) + 1):
                        for y in combinations(face, size):
                            best = min(best, cost + pair(seed.union(y)))
        return best

    return solve(frozenset(), n)


def stalled(n, g, seeds, labels):
    """Certify that the first layer cannot solve any nonconstant face."""
    if labels[0, 0] is not None:
        return False
    # Success after a comparison uses at most this many pins. If no such
    # constant exists, only direct tests could finish at the first layer.
    maximum = max((len(signed(f)) for group in seeds.values() for f in group),
                  default=0) + g + 1
    for (a, b), label in labels.items():
        if label is not None:
            if (a | b).bit_count() <= maximum:
                return False
            continue
        for i in coordinates(n):
            if not i & (a | b) and labels.get((a | i, b)) is not None:
                if labels.get((a, b | i)) is not None:
                    return False
    return True


def exercise(n, values, *, compare=False):
    """Observe public trials, including cache growth and failed guesses."""
    real_table, real_expand = learner._table, learner._expand
    pos, neg = true_primes(n, values)
    minimum = optimum(n, values)
    calls = set()
    trials = []
    restarts = 0

    def oracle(x):
        assert type(x) is int and 0 <= x < 1 << n and x not in calls
        calls.add(x)
        return values[x]

    def inspect(cache, g):
        nonlocal restarts
        rows = len(cache.positive) + len(cache.negative)
        assert g == len(trials) and rows == restarts
        try:
            seeds, labels = real_table(cache, g)
        except learner._Restart:
            restarts += 1
            assert len(cache.positive) + len(cache.negative) == restarts
            assert len(set(cache.positive)) + len(set(cache.negative)) == restarts
            assert set(cache.positive) <= pos and set(cache.negative) <= neg
            raise
        assert len(cache.positive) + len(cache.negative) == rows
        check_table(n, g, values, cache, seeds, labels)
        if n <= 6 or g == 0:
            cost = reference_cost(n, g, seeds, labels)
        elif stalled(n, g, seeds, labels):
            cost = inf
        else:
            # On our seven-bit successes the returned cost must meet
            # the independent lower bound over all ordinary trees.
            cost = minimum
        if compare:
            assert reference_cost(n, g, seeds, labels, keep_all=True) == inf
        trials.append(cost)
        return seeds, labels

    def expand(plan, counts):
        raw = real_expand(plan, counts)
        assert check_shape(raw, n, fresh=False) == plan.cost
        assert all(learner.evaluate(raw, x) == y for x, y in enumerate(values))
        return raw

    stats = {}
    with patch.object(learner, "_table", inspect), patch.object(learner, "_expand", expand):
        tree = learner.learn(oracle, n, stats=stats)
    assert len(trials) == stats["g"] + 1
    assert all(cost == inf for cost in trials[:-1])
    assert trials[-1] == stats["cost"]
    assert stats["primes"] == restarts <= len(pos) + len(neg)
    assert stats["queries"] == len(calls) <= (n + 1) * restarts
    assert stats["leaves"] == check_shape(tree, n)
    assert stats["leaves"] <= stats["cost"] <= stats["cap"]
    g = stats["g"]
    annotations = sum((n + 1)**k for k in range(g + 2)
                      for _ in combinations(range(n), k))
    assert stats["cap"] == (n * 2**(g + 1) + 1) * annotations
    assert len(pos) + len(neg) <= minimum <= stats["leaves"]
    for x, label in enumerate(values):
        assert learner.evaluate(tree, x) == label
    return stats


def cache_checks():
    def forbidden(_):
        raise AssertionError("symbolic edge operations must use only the cache")

    # A label learned during minimization does not on its own cover a word.
    cache = learner._Cache(lambda x: bool(x & 4) or x & 3 == 3, 3)
    for x in (0, 3):
        try:
            cache.lookup(x)
        except learner._Restart:
            assert cache.asked[3] == 1
        else:
            raise AssertionError("a new row should restart the trial")
    assert cache.negative == [6] and cache.positive == [3]
    assert cache.lookup(0) == 0 and cache.lookup(3) == 1

    # Only some rows are present. Unseen edges must not enter M(j, B).
    partial = learner._Cache(forbidden, 5)
    partial.positive = [3, 12]
    partial.negative = [21, 26]
    for g in range(4):
        expected, covered = literal_seeds(5, g, partial)
        assert len(covered) < 32 and learner._seeds(partial, g) == expected

    # One subcube represents 2**1197 edges in a single direction.
    wide = learner._Cache(forbidden, 1200)
    j = 1 << 1199
    wide.positive, wide.negative = [j | 1], [j | 2]
    assert learner._seeds(wide, 0) == {j: ((1, 2),)}
    assert learner._mandatory(learner._edges(wide)[j], (4, 8)) == (5, 10)

    # Track the actual endpoints. Each flip starts again from the same pair.
    trace = []
    probe = learner._Cache(forbidden, 4)

    def lookup(x):
        trace.append(x)
        return int(bool(x & 2))

    probe.lookup = lookup
    assert probe.precheck((4, 8)) is None
    assert trace == [4, 7, 5, 7, 1, 3, 13, 15]


def boundary_checks():
    # Reject the first valid plan by shrinking only its output allowance.
    # No subtree can be materialized before the next trial succeeds.
    limits = []
    real_limit, real_expand = learner._limit, learner._expand

    def limit(n, g):
        limits.append(g)
        return 1 if g == 0 else real_limit(n, g)

    def expand(plan, counts):
        assert limits == [0, 1] and plan.cost <= counts["cap"]
        return real_expand(plan, counts)

    with patch.object(learner, "_limit", limit), patch.object(learner, "_expand", expand):
        tree = learner.learn(lambda x: bool(x), 2)
    assert check_shape(tree, 2) == 3

    # Neither the cache nor output processing needs Python recursion.
    n = 1200
    stats = {}
    assert learner.learn(lambda _: 0, n, stats=stats) == 0
    assert stats["queries"] == n + 1
    zero, chain = learner._Plan(1, 0), learner._Plan(1, 1)
    for i in range(n):
        chain = learner._Plan(i + 2, 1 << i, (zero, chain))
    tree = learner._fresh(learner._expand(chain, stats), stats)
    assert check_shape(tree, n) == n + 1
    assert learner.evaluate(tree, 0) == 0 and learner.evaluate(tree, (1 << n) - 1) == 1

    # Expanding two references to one plan makes two different tuples.
    fork = learner._Plan(2, 2, (zero, learner._Plan(1, 1)))
    shared = learner._Plan(4, 1, (fork, fork))
    assert check_shape(learner._expand(shared, stats), 2) == 4


def check():
    cache_checks()
    boundary_checks()
    guesses = Counter()
    totals = Counter()
    for n in range(5):
        for values in increasing_tables(n):
            stats = exercise(n, values)
            guesses[stats["g"]] += 1
            totals.update(words=len(values), queries=stats["queries"], primes=stats["primes"])
    assert sum(guesses.values()) == 199 and totals["words"] == 2880
    print("all 199 increasing targets through four bits, 2880 words")
    print("winning guesses", dict(sorted(guesses.items())), "queries", totals["queries"],
          "primes", totals["primes"])

    examples = [
        ("two pairs", 4, lambda x: x & 3 == 3 or x & 12 == 12),
        ("shared guard", 5, lambda x: (bool(x & 2) or x & 12 == 12) if x & 1
         else bool(x & 2 and x & 16)),
        ("five-way AND", 5, lambda x: x == 31),
        ("majority", 5, lambda x: x.bit_count() >= 3),
        ("overlapping terms", 6, lambda x: x & 7 == 7 or x & 60 == 60),
        ("four terms", 7, lambda x: any(x & p == p for p in (7, 34, 60, 72))),
        ("seven-bit majority", 7, lambda x: x.bit_count() >= 4),
    ]
    for name, n, target in examples:
        values = tuple(int(target(x)) for x in range(1 << n))
        compare = name in ("five-way AND", "overlapping terms")
        stats = exercise(n, values, compare=compare)
        if compare:
            assert stats["g"] == 0 and stats["early_drops"] > 0
        if name == "overlapping terms":
            assert stats["dropped"] and stats["leaves"] < stats["cost"]
        if name == "four terms":
            assert stats["dropped"] and stats["retained"]
        if name == "seven-bit majority":
            assert stats["g"] == 2 and stats["leaves"] == 70
        print(name, "g", stats["g"], "calls", stats["queries"], "cost", stats["cost"],
              "leaves", stats["leaves"])
    print("keeping all answers failed on two g=0 tables")
    print("partial cache, separate flips, cap before expansion, 1200-bit path passed")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("run the checks with Python assertions enabled")
    check()
