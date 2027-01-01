"""Test arbitrary pairs of arms of weight at least two."""

from functools import cache
from itertools import product

from closure import minima
from panels import bottom, cover, singleton
from profiles import TRI, I, P, bases, bits, concat, indices, inverse_tests, leaves, six


def table_product():
    # The bottom star is fixed: all four triangles are ordinary.
    under = bottom(*([tuple(TRI)] * 4))
    rows = [[0] * 51 for _ in six]
    for k, a, b in product(bits(under), range(1, 51), range(1, 51)):
        rows[a][b] |= singleton(k, a, b)

    @cache
    def right(m):
        ans = []
        for row in rows:
            v = 0
            for i in indices(m):
                v |= row[i]
            ans.append(v)
        return ans

    def multiply(a, b):
        result = 0
        vector = right(b)
        for j in indices(a):
            result |= vector[j]
        return result

    return multiply


def outer(arms):
    """For a panel with at least one nonpure arm, return unmet initial demands."""
    multiply = table_product()
    k, t = bases()
    demands = sorted(inverse_tests()[3], key=lambda d: (d.bit_count(), d))

    @cache
    def complete(m):
        # Every actual table contains m and meets all the demands.
        if any(q & m == q for q in t):
            return
        for test in demands:
            if not m & test:
                for i in bits(test):
                    complete(m | (1 << i))
                return
        raise AssertionError(("uncovered extension", m))

    @cache
    def missing(m):
        complete(m)
        return tuple(x for x in demands if not x & m)

    left = minima(concat(i, m) for i in (I, P) for m in arms)
    right = minima(
        concat(concat(i, m), j) for i, j in product((I, P), repeat=2) for m in arms
    )
    for a, b in product(left, right):
        outcome = multiply(a, b)
        assert not missing(outcome)
    print("Two nonpure arms", len(left), len(right), len(left) * len(right), flush=True)

    tested = 0
    failed = []
    for v in arms:
        for f in range(8):
            i = P if f & 1 else I
            b = concat(concat(P if f & 2 else I, v), P if f & 4 else I)
            for n in range(2, 6):
                tested += 1
                m = multiply(concat(i, leaves(n)), b)
                if needed := missing(m):
                    failed.append((n, f, v, m, needed))
    print("One pure arm", tested, "need repair", len(failed), flush=True)
    remain = set()
    residue = 0
    deeper = 0
    for k, f, v, m, needed in failed:
        for n in range(k, 3 if k == 2 else 10, 3):
            residue += 1
            _, bad = cover(n, f, ("h",), needed, secret=v)
            if bad:
                deeper += 1
                assert n == 2
                for req in bad:
                    remain.add((f, tuple(req)))
    print(
        "One arm residue tests",
        residue,
        "deeper",
        deeper,
        "open",
        sorted(remain),
        flush=True,
    )
    return remain
