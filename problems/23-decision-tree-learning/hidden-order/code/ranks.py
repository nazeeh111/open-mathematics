"""Check mixed ranks, exact separators and prefix filters for small tables."""
from collections import Counter
from fractions import Fraction
from itertools import permutations, product, combinations

from cases import families, word
from layout import Layout


def rank(matrix):
    basis = {}
    for row in matrix:
        row = list(map(Fraction, row))
        for i in range(len(row)):
            a = row[i]
            if not a:
                continue
            if i in basis:
                row = [u - a*v for u, v in zip(row, basis[i])]
            else:
                basis[i] = [u/a for u in row]
                break
    return len(basis)


def cuts(ground):
    for k in range(len(ground) + 1):
        for row in combinations(sorted(ground), k):
            yield frozenset(row)


def minor_test(terms, n, S, symbolic):
    left, right = sorted(S), sorted(set(range(n))-S)
    values = (2, 5, 7, 11, 13, 17, 23, 29)[:n]
    # Directly differentiate each binary monomial at an integer point.
    def entry(i, j):
        total = 0
        for x in terms:
            if x[i] and x[j]:
                value = 1
                for a, bit in enumerate(x):
                    if bit and a not in (i, j):
                        value *= values[a]
                total += value
        return total
    point = rank([[entry(i,j) for j in right] for i in left])
    cols = list(product((0, 1), repeat=len(right)))
    array = []
    for row in product((0, 1), repeat=len(left)):
        prefix = {x for x in terms if tuple(x[i] for i in left) == row}
        support = {tuple(x[i] for i in right) for x in prefix}
        array.append([int(z in support) for z in cols])
    dim = rank(array)
    assert point <= symbolic <= dim <= 1 + 2**(2**symbolic - 1), (terms, S, point, symbolic, dim)
    assert len(set(map(tuple, array))) <= 2**dim
    return int(point == symbolic)


def inspect(family, n, audit):
    order = Layout(n, family)
    V = order.V
    tables = {c: order.cut(c) for c in cuts(V)}
    for x, k in tables.items():
        assert k == tables[V-x]
        audit["evaluated_matches"] += minor_test(family, n, x, k)
        audit["cuts"] += 1
        for y in tables:
            assert k + tables[y] >= tables[x&y] + tables[x|y]
            audit["submodular"] += 1
            if x <= y:
                val = min(tables[z] for z in tables if x <= z <= y)
                got, c = order.separator(x, y, n)
                assert x <= c <= y and got == val == tables[c]
                if val:
                    assert order.separator(x, y, val-1) is None
                audit["separators"] += 1

    def width(seq):
        return max(tables[frozenset(seq[:j])] for j in range(n+1))

    best = min(map(width, permutations(range(n))))
    for mode in (False, True):
        k, seq = order.solve(small=mode)
        assert k == best == width(seq)
    audit["families"] += 1
    audit["cancellations"] += order.stats["cancellations"]
    # Mask *entire* n-bit words before projecting to the suffix.
    for j in range(n+1):
        for a in product((0, 1), repeat=j):
            prior = [x for x in family if x[:j] != a and all(l <= r for l, r in zip(x, a))]
            masked = Layout(n, prior)
            for s, price in tables.items():
                assert masked.cut(s) <= 2*price
                audit["masks"] += 1


def run():
    assert rank([[1, 1], [1, 1]]) == 1
    assert rank([[1, 1], [1, 0]]) == 2
    audit = Counter()
    for n in range(5):
        for A in families(n):
            inspect([word(v, n) for v in A], n, audit)
    assert audit["families"] == 199
    # A rank-one rectangle with a genuine determinant cancellation.
    rectangle = Layout(4, [(1,0,1,0), (0,1,1,0), (1,0,0,1), (0,1,0,1)])
    assert not rectangle.nonzero((0,1), (2,3))
    assert rectangle.stats["cancellations"] == 1
    # Evaluation at a single point may miss rank. On the cut 01|234,
    # H equals [[1, 1, 0], [1, X4, X3]]. At (0,0,0,0,1) it has rank 1.
    singular = Layout(5, [(1,0,1,0,0), (1,0,0,1,0),
                          (0,1,1,0,0), (0,1,0,1,1)])
    assert singular.cut({0,1}) == 2 > rank([[1,1,0], [1,1,0]])
    return dict(audit)


if __name__ == "__main__":
    import json
    if not __debug__:
        raise ValueError("Run without -O")
    print(json.dumps(run(), indent=2, sort_keys=True))
