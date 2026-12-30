"""Finite checks of profiles.py. Run with python3 -B check_profiles.py."""

from collections import Counter
from fractions import Fraction
from functools import cache, reduce
from itertools import product
from math import prod
from operator import or_
from unittest import TestCase
from unittest.mock import patch

import profiles

raises = TestCase().assertRaises


def submasks(mask):
    value = mask
    while True:
        yield value
        if not value:
            return
        value = (value - 1) & mask


def all_unions(columns):
    """Recompute every subset from scratch, in binary cost order."""
    return [
        reduce(or_, (c for i, c in enumerate(columns) if mask >> i & 1), 0)
        for mask in range(1 << len(columns))
    ]


def matrix(columns, height):
    m = len(columns)
    values = all_unions(columns)
    representatives = {}
    for mask, union in enumerate(values):
        representatives.setdefault(union, mask)
    r = len(representatives)
    assert profiles.unions(columns, r) == representatives
    with raises(profiles.TrialRejected):
        profiles.unions(columns, r - 1)
    rows = [sum(1 << i for i, c in enumerate(columns) if c >> j & 1)
            for j in range(height)]
    assert len(set(all_unions(rows))) == r

    # Direct conditional probabilities of individual outcomes. Their inverse
    # product has log base two equal to r times the conditional entropy.
    outcomes = tuple(representatives.values())
    floors = profiles.entropy_floors(representatives, m)
    assert len(floors) == m
    for i, w in enumerate(floors):
        prefix = (1 << i) - 1
        before = Counter(x & prefix for x in outcomes)
        after = Counter(x & (2 * prefix + 1) for x in outcomes)
        ratio = prod(Fraction(before[x & prefix], after[x & (2 * prefix + 1)])
                     for x in outcomes)
        assert (1 << (r * w)) <= ratio**m < (1 << (r * (w + 1)))
    if m:
        assert (1 << sum(floors)) <= r**m < (1 << (sum(floors) + m))
    for mask in range(1 << m):
        if representatives[values[mask]] == mask:
            assert all(representatives[values[x]] == x for x in submasks(mask))
        count = len({values[x] for x in submasks(mask)})
        weight = sum(w for i, w in enumerate(floors) if mask >> i & 1)
        assert 1 << weight <= count**m

    # D(T) records the columns that miss containment in T. Directly project
    # the matrix after an adverse answer and count the surviving unions.
    family = {sum(1 << i for i, c in enumerate(columns) if c & ~t)
              for t in representatives}
    assert len(family) == r and all(x | y in family for x in family for y in family)
    frequencies = []
    for i, c in enumerate(columns):
        freq = sum(d >> i & 1 for d in family)
        residual = [v & ~c for j, v in enumerate(columns) if i != j]
        assert len(set(all_unions(residual))) == r - freq
        frequencies.append(freq)
    if r > 1:
        assert 256 * max(frequencies) >= r
    return rows, r, frequencies


def check_matrices():
    count = 0
    for height in range(4):
        for width in range(5):
            for columns in product(range(1 << height), repeat=width):
                matrix(columns, height)
                count += 1
    assert count == 5058
    # Every nonempty column contains row zero. The first column occurs in
    # just one D(T), so taking the first nonempty column would fail here.
    columns = (1, *(1 | 1 << i for i in range(1, 10)), 0, 3)
    rows, r, freq = matrix(columns, 10)
    assert r == 513 and freq[0] == 1
    # Exercise the implementation's exhaustion choice on all four sides.
    free = (1 << len(columns)) - 1
    side = {1 << j: row for j, row in enumerate(rows)}
    for kind in range(4):
        sides = ({}, {})
        sides[kind % 2].update(side)
        face = profiles._Face(0, free, sides, {})
        selected = [0] * 4
        selected[kind] = free if kind < 2 else sum(side)
        bit, mark = profiles._exhaust(face, selected, 2)
        assert bit.bit_count() == 1 and mark == 1 - kind % 2
        assert 256 * freq[bit.bit_length() - 1] >= r
    print(f"Matrices: {count} through 3 by 4, plus one 10 by 12 with {r} unions")


@cache
def leaf_count(table):
    """Minimum ordinary tree size, by trying every possible first query."""
    if min(table) == max(table):
        return 1
    return min(
        sum(leaf_count(tuple(v for x, v in enumerate(table) if (x >> i & 1) == a))
            for a in (0, 1))
        for i in range(len(table).bit_length() - 1)
    )


def extremal_words(table):
    n = len(table).bit_length() - 1
    return {x for x, v in enumerate(table)
            if all(table[x ^ (1 << i)] != v for i in range(n) if (x >> i & 1) == v)}


def check_faces(table, extreme):
    """Compare inherited pivotal directions to all changing edges on each face."""
    full = len(table) - 1
    negative = [x ^ full for x in extreme if not table[x]]
    positive = [x for x in extreme if table[x]]
    faces = 0
    for free in range(full + 1):
        for ones in submasks(full ^ free):
            zeros = full ^ free ^ ones
            records = set()
            for a in negative:
                for b in positive:
                    if a & ones or b & zeros:
                        continue
                    direction = a & b & free
                    assert direction == a & b and direction
                    if direction.bit_count() == 1:
                        high = ones | b
                        assert table[high] == 1 and table[high ^ direction] == 0
                        records.add(direction)
            edges = {x ^ y for x in submasks(free) for y in submasks(free)
                     if (x ^ y).bit_count() == 1 and table[ones | x] != table[ones | y]}
            assert records == edges
            faces += 1
    return faces


def tree_shape(tree, free):
    if isinstance(tree, int):
        assert tree in (0, 1)
        return 0, 1
    bit, low, high = tree
    assert isinstance(tree, tuple) and bit > 0 and bit.bit_count() == 1 and bit & free
    d0, s0 = tree_shape(low, free ^ bit)
    d1, s1 = tree_shape(high, free ^ bit)
    return 1 + max(d0, d1), s0 + s1


def run(table, *, s=None, epsilon=Fraction(1, 10), **options):
    n = len(table).bit_length() - 1
    optimal = s is None
    if optimal:
        s = leaf_count(table)
    extreme = extremal_words(table)
    calls, stats = [], {}

    def oracle(x):
        assert 0 <= x < len(table)
        calls.append(x)
        return table[x]

    tree = profiles.learn(oracle, n, s, epsilon, stats=stats, **options)
    assert len(calls) == stats["queries"] <= (n + 1) * s
    assert stats["repairs"] <= stats["primes"] <= len(extreme) <= s
    depth, size = tree_shape(tree, len(table) - 1)
    assert depth <= stats["depth_limit"] <= n
    errors = 0
    for x, value in enumerate(table):
        node = tree
        while isinstance(node, tuple):
            bit, low, high = node
            node = high if x & bit else low
        assert profiles.evaluate(tree, x) == node
        errors += node != value
    assert errors <= epsilon * len(table)
    if stats["depth_limit"] == n:
        assert errors == stats["cutoffs"] == 0
        assert stats["primes"] == len(extreme) and extreme.issubset(calls)
        if optimal:
            assert size >= s
    return stats, tree, calls, errors


def check_tables():
    counts, totals = [], Counter()
    for n in range(5):
        count = 0
        edges = [(x, x | 1 << i) for x in range(1 << n)
                 for i in range(n) if not (x >> i & 1)]
        for table in product((0, 1), repeat=1 << n):
            if any(table[x] > table[y] for x, y in edges):
                continue
            stats, _, _, errors = run(table)
            old, _, _, old_errors = run(table, cores=False)
            assert old_errors == 0 and old["trials"] == 1
            assert errors == 0 and stats["trials"] == 1
            count += 1
            totals.update(stats)
            totals["words"] += len(table)
            totals["faces"] += check_faces(table, extremal_words(table))
        counts.append(count)
    assert counts == [2, 3, 6, 20, 168]
    assert totals["words"] == 2880 and totals["faces"] == 14213
    assert all(totals[k] for k in ("up_steps", "repairs", "splits", "exhaustions"))
    print(f"Exact: {counts} tables by dimension, {totals['words']} words, "
          f"{totals['faces']} restricted faces, {totals['queries']} real calls")


def check_search():
    pairs = tuple(int(x & 3 == 3 or x & 12 == 12) for x in range(16))
    assert leaf_count(pairs) == 7
    options = dict(k=1, b=1, h=1, search_limit=100, cores=False)
    result = run(pairs, **options)
    assert run(pairs, **options) == result  # Tree, calls, counters and error
    stats, _, calls, _ = result
    keys = ("up_steps", "down_steps", "splits", "repairs")
    assert all(stats[key] > 0 for key in keys)
    print("Disjoint pairs:", {key: stats[key] for key in keys})

    failed = {}
    with raises(profiles.TrialRejected):
        profiles.learn(pairs.__getitem__, 4, 7, k=1, b=1, search_limit=0, stats=failed)
    assert failed["rejections"] == 1 and failed["up_steps"] == failed["down_steps"] == 0
    retried, _, queries, _ = run(pairs, search_limit=0, cores=False)
    assert (retried["trials"], retried["rejections"]) == (4, 3)
    assert (retried["k"], retried["b"]) == (8, 2) and queries == calls
    print(f"Doubling: {retried['rejections']} rejections, {len(queries)} calls overall")

    # Six kinds can use a different path. Test a tighter-than-promised
    # threshold on a fifth bit that joins the pairs through a third term.
    join = tuple(pairs[x & 15] | int(x & 21 == 21) for x in range(32))
    stats, _, _, _ = run(join, k=1, b=1, h=2, search_limit=300)
    assert all(stats[key] for key in keys + ("exhaustions",))
    print("Linked pairs:", {key: stats[key] for key in keys + ("exhaustions",)})

    majority = tuple(int(x.bit_count() >= 3) for x in range(32))
    stats, *_ = run(majority, k=1, b=1, h=0, search_limit=0)
    assert stats["primes"] == leaf_count(majority) == 20
    cycle = tuple(int(any(x & e == e for e in (3, 6, 12, 24, 48, 33))) for x in range(64))
    stats, *_ = run(cycle)
    assert stats["splits"] and stats["exhaustions"] and stats["repairs"] > 1


def check_cutoff():
    # OR on 12 bits has a 13-leaf tree. A deliberately small mark budget
    # brings the cutoff into range without changing the precision formula.
    table = (0,) + (1,) * 4095
    options = dict(s=13, k=1, b=1, mark_limit=1)
    stats, _, _, errors = run(table, epsilon=Fraction(1, 2), **options)
    assert stats["depth_limit"] == 8 and stats["cutoffs"] > 0
    assert errors == 31
    below = Fraction(1, 2) - Fraction(1, 2**61)
    exact, _, _, errors2 = run(table, epsilon=below, **options)
    assert exact["depth_limit"] == 12 and errors2 == 0
    with raises(profiles.TrialRejected):
        profiles.learn(int, 1, 2, k=1, b=1, mark_limit=0)
    print(f"12-bit OR: {errors} errors at depth 8, {errors2} at depth 12")


def check_queries():
    # A high-index dictator saturates the (n+1)s bound without enumerating
    # a truth table. Check that a short budget stops before calling again.
    n, s = 83, 2
    bit = 1 << (n - 1)
    bound = (n + 1) * s
    calls = []

    def oracle(x):
        assert 0 <= x < 1 << n
        calls.append(x)
        return int(bool(x & bit))

    assert profiles.learn(oracle, n, s, query_limit=bound) == (bit, 0, 1)
    assert len(calls) == bound
    full = calls.copy()
    for limit in (0, bound - 1):
        calls.clear()
        with raises(profiles.QueryLimit):
            profiles.learn(oracle, n, s, query_limit=limit)
        assert calls == full[:limit]
    print(f"83-bit dictator: {bound} calls, short budgets stopped before excess calls")


def check_late_finish():
    """Force a legal split history to exercise the switch after J marks."""
    # On 65-bit OR each positive row is a singleton. Except every positive
    # row but one, then ask for its bit. A zero kills the lone unexcepted
    # record. All survivors were excepted, so their weights must stay one.
    def prescribed(face, b, h, limit, stats):
        index, bit = next(iter(face.rows[1].items()))
        mask = sum(face.rows[1]) ^ index
        remaining = [r for r in face.weights if not r[3] & mask]
        assert b == 1 and mask.bit_count() <= h
        assert len(remaining) == 1 and remaining[0][0] == bit
        assert all(w == 1 for w in face.weights.values())
        return (0, 0, 0, mask), (bit, 0)

    # Only split selection is prescribed. Learning the certificates, repairs,
    # history, the J = 64 switch, exhaustion and verification all run normally.
    stats = {}
    with patch.object(profiles, "_search", prescribed):
        tree = profiles.learn(bool, 65, 66, k=1, b=1, stats=stats, cores=False)
    assert stats["primes"] == 66 and stats["queries"] <= 66 * 66
    assert stats["splits"] >= 64 and stats["exhaustions"] == 1
    used = 0
    while isinstance(tree, tuple):
        bit, tree, high = tree
        assert high == 1 and not bit & used and bit.bit_count() == 1
        used |= bit
    assert tree == 0 and used == (1 << 65) - 1
    print("Prescribed 65-bit OR history: switched to exhaustion after 64 marks")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are active")
    check_matrices()
    check_tables()
    check_search()
    check_cutoff()
    check_queries()
    check_late_finish()
