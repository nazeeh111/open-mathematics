"""Independent small-cube class, obstruction and tree checks for groups.py."""
from fractions import Fraction
from itertools import combinations
from random import Random
from functools import lru_cache

from groups import (bits, subsets, union, value, discover, compile_tree, predict,
                    transversals, cutoff, recognize, Obstruction, learn)


@lru_cache(None)
def monotone(n):
    if not n:
        return ((0,), (1,))
    return tuple(lo + hi for lo in monotone(n - 1) for hi in monotone(n - 1)
                 if all(a <= b for a, b in zip(lo, hi)))


def exact_class(f, free, high, r):
    """Classify from all negative graph components, without using repairs."""
    if not f(free | high) or f(high):
        return True
    neg = []
    pos = []
    for x in subsets(free):
        if f(x | high):
            if not any(f(high | (x ^ i)) for i in bits(x)):
                pos.append(x)
        elif all(f(high | x | i) for i in bits(free ^ x)):
            neg.append(free ^ x)
    pending = free
    while pending:
        block = pending & -pending
        while True:
            expanded = block | union(edge for edge in neg if edge & block)
            if expanded == block:
                break
            block = expanded
        if any((p & block).bit_count() > r for p in pos):
            return False
        pending ^= block
    return True


def smallest(f, full, r):
    for size in range(full.bit_count() + 1):
        for names in combinations(bits(full), size):
            c = sum(names)
            if all(exact_class(f, full ^ c, high, r) for high in subsets(c)):
                return size
    raise AssertionError


def leaves(tree):
    if not isinstance(tree, tuple):
        return 1
    return leaves(tree[1]) + leaves(tree[2])


def trial(f, n, r, counters, details=False):
    full = (1 << n) - 1
    assert all(not f(x) or all(f(x | i) for i in bits(full ^ x)) for x in subsets(full))
    target = smallest(f, full, r)
    # This is always a valid bound via the tree querying all inputs.
    s = 1 << n

    def verify_obstruction(free, high, cause):
        assert not high & free
        assert not (high | free) & ~full
        assert free.bit_count() <= 4 * r**2
        assert not exact_class(f, free, high, r), (n, r, free, high, cause)
        counters["obstructions"] += 1

    if target:
        assert discover(f, full, r, s, target - 1, counters, verify_obstruction) is None
        counters["budgets-rejected"] += 1
    result = discover(f, full, r, s, target, counters, verify_obstruction)
    c, tables = result
    assert c.bit_count() == target
    for high, factors in tables.items():
        seen = c
        for factor in factors:
            support = union(factor)
            assert not seen & support
            seen |= support
            assert all(a.bit_count() <= r for a in factor)
        assert seen & ~full == 0
    tree = compile_tree(result, r, s, Fraction(1, s + 1))
    for x in subsets(full):
        assert value(tables[c & x], x) == f(x)
        # Error below one word forces exactness.
        assert predict(tree, x) == f(x)
    counters["fits"] += 1
    counters["words"] += 1 << n
    if details:
        print(f"n={n}, width={r}, minimum controls={target}, "
              f"selected={c:#x}, ordinary leaves={leaves(tree)}")
    return target


def changing(groups, r):
    n = max(max(g) for partition in groups for g in partition) + 1
    data = (1 << n) - 1

    def f(x):
        c = x >> n
        if c == 0:
            return (x & data) == data
        if c == 3:
            return bool(x & data)
        return all(sum((x >> i) & 1 for i in g) >= r for g in groups[c - 1])

    return f, n + 2


def check_capped_bfs():
    rng = Random(4097)
    checks = 0
    for _ in range(90):
        edges = sorted(set(rng.sample(range(64), rng.randint(0, 9))))
        hits = lambda x: all(e & x for e in edges)
        expected = {x for x in range(64) if hits(x) and
                    all(not hits(x ^ i) for i in bits(x))}
        for cap in (1, 2, 3, 65):
            got = transversals(edges, cap)
            assert len(got) == len(set(got)) == min(cap, len(expected))
            assert set(got) <= expected
            checks += 1
    print("Capped transversal checks", checks)


def check_cutoffs():
    eps = Fraction(1, 4)
    n = 80
    full = (1 << n) - 1
    s = n + 1
    # Every successful path of the OR encounters the first high bit.
    result = discover(lambda x: bool(x), full, 1, s, 0)
    out = compile_tree(result, 1, s, eps)
    trials = cutoff(1, eps)
    assert trials == 2 < n
    seen = 0
    for _ in range(trials):
        i, left, right = out
        assert right == 1 and not i & seen
        seen |= i
        out = left
    assert out == 0 and seen.bit_count() == trials
    miss = Fraction(1, 2**trials) - Fraction(1, 2**n)
    assert 0 < miss < eps
    # All 80 bits of the AND are mandatory.
    result = discover(lambda x: x == full, full, 1, s, 0)
    assert compile_tree(result, 1, s, eps) == 0
    assert Fraction(1, 2**n) < eps
    print("80-bit cutoffs verified, OR tests", trials)


def check_many_groups():
    for groups in (((64, 3), (128, 12), (256, 48)),
                   ((24, 1), (96, 2), (384, 4))):
        p = union(ref for ref, repair in groups)

        def target(x):
            return bool(x & p) and all(x & ref == ref or x & repair == repair
                                       for ref, repair in groups)

        assert sum(target(x) for x in range(512)) > 0
        try:
            recognize(target, 511, 2, 512)
        except Obstruction as ob:
            assert ob.cause == 'many-groups' and ob.free.bit_count() == 7
            assert not exact_class(target, ob.free, ob.high, 2)
        else:
            raise AssertionError("Expected a seven-name obstruction")
    print("Two further seven-name obstructions verified from nine-bit targets.")


def check_overflow():
    # Three pre-existing three-position blocks. A conflict involves just
    # one role from each. The proof retains one complete linking witness.
    blocks = [tuple(1 << (5 * j + i) for i in range(5)) for j in range(3)]
    full = (1 << 15) - 1
    def target(z):
        return any(z & b for _, _, b, _, _ in blocks) and all(
            (z & y) or ((z & (b | x)) and (z & d) and (z & e))
            for x, y, b, d, e in blocks)

    p = union(b | d | e for _, _, b, d, e in blocks)
    roles = union(b for _, _, b, _, _ in blocks)
    add = union(x for x, _, _, _, _ in blocks)
    assert exact_class(target, roles | add, p ^ roles, 3)
    try:
        recognize(target, full, 3, 1 << 15)
    except Obstruction as ob:
        assert ob.cause == "joint-oversize"
        assert (ob.free & p).bit_count() == 5
        assert not exact_class(target, ob.free, ob.high, 3)
        print("Three-block overflow. Roles, free bits",
              (ob.free & p).bit_count(), ob.free.bit_count())
    else:
        raise AssertionError("Expected a product obstruction")


def test_ordinary():
    # A real eight-bit oracle and a nine-leaf exact comparison tree.
    # Test the two unrestricted bits first, then c, then five more bits.
    # Use one enumerated word per input and check all predictions.
    def f(x):
        return bool((x & 3) or (x & 128 and x & 124))

    for denominator in (2, 4, 8, 16, 512):
        eps = Fraction(1, denominator)
        tree = learn(8, 1, 9, 1, eps, f)
        assert tree is not None
        mistakes = 0
        for x in range(256):
            out = predict(tree, x)
            assert not out or f(x)
            mistakes += out != f(x)
        assert mistakes * denominator <= 256
    print("Five one-sided comparisons passed.")


def main():
    stats = dict(obstructions=0, fits=0, words=0)
    stats["budgets-rejected"] = 0
    check_capped_bfs()
    for n in range(5):
        for table in monotone(n):
            for r in (1, 2, 3):
                trial(table.__getitem__, n, r, stats)
    print("Full census through four bits", stats.copy())

    for table in monotone(5)[::127]:
        for r in (1, 2, 3):
            trial(table.__getitem__, 5, r, stats)

    # Highest-index roles form the initial prime unless a formula is constant.
    fixtures = [
        (3, 1, (6, 1)),             # two forced groups, merged above width
        (3, 2, (6, 1)),             # successful common repair
        (4, 1, (12, 5, 10)),        # two simultaneous repairs fail
        (4, 2, (12, 5, 10)),        # merging is allowed
        (4, 2, (8, 7)),             # one loss, large restoration step
        (5, 2, (24, 1, 14)),        # one term too wide after a merger
        (5, 2, (28, 17, 14, 7, 11)),  # a two-block conflict forces three names together
        (7, 2, (96, 33, 66, 28)),   # joint merger then large external repair
        (6, 2, (56, 49, 42, 28, 35, 21, 14)),  # three affected groups
    ]
    for n, r, rows in fixtures:
        trial(lambda x: any(x & a == a for a in rows), n, r, stats)

    examples = (
        (((0, 1), (2, 3), (4, 5)), ((1, 2), (3, 4), (5, 0))),
        (((0, 1, 2, 3), (4, 5, 6, 7)), ((0, 2, 4, 6), (1, 3, 5, 7))),
    )
    for r, groups in enumerate(examples, 1):
        f, n = changing(groups, r)
        assert trial(f, n, r, stats, details=True) == 2

    print("Combined", stats)
    needed = {"shared", "joint", "joint-oversize", "shared-oversize",
              "long-in-block", "long-single-step", "wide-term", "many-groups"}
    assert needed <= set(stats), needed - set(stats)
    check_many_groups()
    check_overflow()
    test_ordinary()
    check_cutoffs()


if __name__ == "__main__":
    main()
