"""All small targets and a family whose given order has large width."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb

from compile_ordered import evaluate, leaves
from learner import recover, proper, forward


def families(n):
    """Every antichain, using the two ordered restrictions of the last bit."""
    if not n:
        yield ()
        yield (0,)
        return
    smaller = list(families(n-1))
    for a, b in product(smaller, repeat=2):
        if all(any(x & z == z for z in b) for x in a):
            yield a + tuple(z | (1 << (n-1)) for z in b if z not in a)


def word(x, n):
    return tuple((x >> i) & 1 for i in range(n))


def verify(n, oracle, s, tolerance, shortcut, count=None):
    requests = []

    def read(x):
        assert len(x) == n and set(x) <= {0, 1}
        requests.append(x)
        return oracle(x)

    primes, order, p, stats = recover(n, s, read, shortcut=shortcut)
    tree = proper(order, p, tolerance, stats)
    assert stats["queries"] == len(requests) == len(set(requests)) <= (n+1)*s
    assert sorted(order) == list(range(n))
    values = dict()
    errors = 0
    for x in product((0, 1), repeat=n):
        y = values[x] = oracle(x)
        assert p(tuple(x[i] for i in order)) == y
        errors += int(evaluate(tree, x) != y)
    positive = tuple(x for x in values if values[x] and all(
        not values[x[:i] + (0,) + x[i+1:]] for i, b in enumerate(x) if b))
    negative = tuple(x for x in values if not values[x] and all(
        values[x[:i] + (1,) + x[i+1:]] for i, b in enumerate(x) if not b))
    assert len(positive)+len(negative) <= s
    assert stats["stored_negatives"] <= len(negative)
    assert stats["queries"] <= (n+1)*(len(positive)+len(negative))
    assert stats["candidates"] <= (s+1) * stats["prefixes"]
    assert primes == positive
    assert errors <= Fraction(stats["unresolved"])*(1 << n) <= (1 << n)*tolerance
    if count is not None:
        count.update(targets=1, assignments=1 << n, covers=stats.get("covered", 0),
                     tests=stats["candidates"], memberships=len(requests),
                     mistakes=errors, leaves=leaves(tree), layouts=stats.get("layouts", 0))
        count["maximum_width"] = max(count["maximum_width"], p.width)
    return stats | dict(errors=errors, order=order, negative=len(negative),
                        native_width=forward(primes, tuple(range(n))).width, n=n)


def all_small():
    count = Counter()
    for n in range(5):
        for family in families(n):
            supports = [word(x, n) for x in family]

            def oracle(x):
                return int(any(all(a <= b for a, b in zip(row, x)) for row in supports))

            record = verify(n, oracle, 1 << n, Fraction(1, 32), False, count)
            assert not record["errors"]
    assert count["targets"] == 199
    return dict(count)


def missing_one(x):
    """All switches work, or exactly one faulty switch with both backups."""
    m = len(x)//3
    missing = [i for i in range(m) if not x[2*m+i]]
    if not missing:
        return 1
    if len(missing) > 1:
        return 0
    i = missing[0]
    return x[i] * x[m+i]


def example(m):
    # Inspect switches until the second failure. If exactly one, read its
    # backups as an AND of two. This tree has 1 + 3m + binomial(m,2) leaves.
    n, s = 3*m, 1 + 3*m + comb(m, 2)
    record = verify(n, missing_one, s, Fraction(1, 16), True)
    assert record["native_width"] == 1 << m
    assert record["primes"] == m + 1
    assert record["negative"] == comb(m, 2) + 2*m
    return record | dict(s=s)



if __name__ == "__main__":
    import json
    if not __debug__:
        raise ValueError("Run without -O")
    print(json.dumps(dict(small=all_small(), backups=[example(m) for m in (3, 4)]),
                     sort_keys=True, indent=2))
