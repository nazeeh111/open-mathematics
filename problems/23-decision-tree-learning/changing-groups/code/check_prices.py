"""Independent small-cube checks for the leaf and query counts."""
from fractions import Fraction
from functools import lru_cache
from math import comb, prod
import json
from groups import bits, union, high_budget, cutoff, discover, compile_tree, predict
from check_groups import monotone, changing


@lru_cache(None)
def prices(table):
    """Minimum number of yes leaves and minimum total size, independently."""
    if table[0] == table[-1]:
        return table[0], 1
    v, s = len(table), len(table)
    for i in bits(len(table) - 1):
        x = prices(tuple(y for a, y in enumerate(table) if not a & i))
        z = prices(tuple(y for a, y in enumerate(table) if a & i))
        v = min(v, x[0] + z[0])
        s = min(s, x[1] + z[1])
    return v, s


@lru_cache(None)
def max_high(clauses):
    """Maximize over both answers and every possible maximizing test."""
    if not clauses or 0 in clauses:
        return 0
    counts = {i: sum(1 for a in clauses if i & a) for i in bits(union(clauses))}
    best = max(counts.values())
    result = 0
    for i, w in counts.items():
        if w == best:
            low = tuple(sorted(n & ~i for n in clauses))
            high = tuple(n for n in clauses if not n & i)
            result = max(result, max_high(low), 1 + max_high(high))
    return result


def decompose(neg):
    pending = union(neg)
    while pending:
        group = pending & -pending
        while True:
            new = union(x for x in neg if x & group)
            if new == group:
                break
            group = new
        pending ^= group
        yield group


def census():
    out = dict(tables=0, live=0, products=0, widths=0, price_equalities=0)
    for n in range(6):
        full = (1 << n)-1
        for table in monotone(n):
            out["tables"] += 1
            if table[0] == table[-1]:
                continue
            out["live"] += 1
            pos = [x for x in range(1 << n) if table[x] and
                   all(not table[x ^ i] for i in bits(x))]
            neg = tuple(x for x in range(1 << n) if not table[full ^ x] and
                        all(table[(full ^ x) | i] for i in bits(x)))
            width = max(x.bit_count() for x in pos)
            m, s = prices(table)
            assert len(neg) <= width*m
            assert len(neg) + len(pos) <= s
            assert (m == 1) == (len(pos) == 1)
            blocks = tuple(decompose(neg))
            if len(blocks) > 1:
                out["products"] += 1
                assert prod(prices(tuple(table[x | (full ^ g)]
                                         for x in range(1 << n)))[0] for g in blocks) == m
            if len(neg) == width*m:
                out["price_equalities"] += 1
            h = max_high(neg)
            for r in range(width, n+1):
                b = high_budget(len(neg), r)
                assert h <= b
                assert m == 1 or 1 << b <= m ** (2*r)
                out["widths"] += 1
    return out


def tail_tests():
    tests = 0
    for b in range(1, 25):
        for eps in [Fraction(1, 2), Fraction(1, 4), Fraction(2, 7), Fraction(1, 100)]:
            t = cutoff(b, eps)
            def tail(n):
                return Fraction(sum(comb(n, i) for i in range(b)), 2**n)
            assert tail(t) <= eps < tail(t-1)
            tests += 1
    return tests


def measure(tree, available, visited):
    if type(tree) is int:
        assert tree in (0, 1)
        return 1, 0
    assert id(tree) not in visited
    visited.add(id(tree))
    i, l, h = tree
    assert i.bit_count() == 1 and available & i
    a, d = measure(l, available ^ i, visited)
    b, e = measure(h, available ^ i, visited)
    return a+b, 1+max(d, e)


def example():
    # One setting requires a high in each row, the other in each column.
    groups = (tuple(tuple(3*i+j for j in range(3)) for i in range(3)),
              tuple(tuple(3*j+i for j in range(3)) for i in range(3)))
    f, n = changing(groups, 1)
    full = (1 << n)-1
    v, s = prices(tuple(int(f(x)) for x in range(1 << n)))
    seen = set()

    def query(x):
        assert not x & ~full
        seen.add(x)
        return f(x)

    stats = {}
    result = discover(query, full, 1, s, 2, stats)
    assert result is not None
    z, tables = result
    assert z.bit_count() == 2 and len(tables) == 4
    samples = []
    for epsilon in (Fraction(1, 4), Fraction(1, 8), Fraction(1, 64), Fraction(1, 4096)):
        tree = compile_tree(result, 1, s, epsilon)
        m, d = measure(tree, full, set())
        misses = 0
        for x in range(1 << n):
            answer = predict(tree, x)
            assert not answer or f(x)
            misses += answer != f(x)
        assert misses <= (1 << n) * epsilon
        samples.append(dict(epsilon=str(epsilon), misses=misses, depth=d, leaves=m))
    return {"controls":z, "queries":len(seen), "visits":stats["visits"],
            "p":v, "s":s, "inputs":1<<n, "trees":samples}


if __name__ == "__main__":
    print(json.dumps(dict(census=census(), tails=tail_tests(), board=example()),
                     indent=2, sort_keys=True))
