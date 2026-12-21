"""Learn from swaps and fit the exact permutation-averaged empirical loss.

The oracle sees only uniform words and transpositions of those words.
The observations for fitting are independent ordinary labeled examples.
Weights are integers with common normalizer (sample count times group order).
"""
from collections import Counter
from itertools import product
from math import factorial, prod
from fractions import Fraction

from compare import check


def classes(n, words, oracle):
    """Connected components of the transpositions surviving all probes."""
    parent = list(range(n))

    def find(i):
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    words = sorted(set(words))
    base = {x: oracle(x) for x in words}
    queries = len(base)
    for i in range(n):
        for j in range(i):
            if find(i) == find(j):
                continue
            ij = (1 << i) | (1 << j)
            for x in words:
                if x & ij in (0, ij):
                    continue
                queries += 1
                if oracle(x ^ ij) != base[x]:
                    break
            else:
                parent[find(i)] = find(j)
    groups = {}
    for i in range(n):
        groups.setdefault(find(i), []).append(i)
    return tuple(tuple(g) for g in groups.values()), queries


def number_of_words(n, eps):
    """A sufficient uniform batch for the swap tests, rounding ln up."""
    if n < 1 or not 0 < eps < 1:
        raise ValueError("invalid n or error")
    x = 16*n*n*int(6*n*n).bit_length()/Fraction(eps)
    return -(-x.numerator // x.denominator)


def levels(t):
    """Pairs (ones, zeros), with every successor occurring earlier."""
    return [(a, k-a) for k in range(t, -1, -1) for a in range(k+1)]


def branch(v, i, flag):
    a, b = v[i]
    return v[:i]+((a+flag, b+1-flag),)+v[i+1:]


def materialize(root, rows, groups):
    pending = [(root, len(rows[root])-1)]
    made = []
    while pending:
        v, c = pending.pop()
        if v is None:
            r = made.pop()
            made.append((c, made.pop(), r))
            continue
        _, _, action = rows[v][c]
        if type(action) is bool:
            made.append(action)
            continue
        i, l, r = action
        pending.append((None, groups[i][sum(v[i])]))
        pending.append((branch(v, i, 1), r))
        pending.append((branch(v, i, 0), l))
    check(len(made) == 1)
    return made[0]


def grouped(groups, s, fresh):
    """At each state store only the strict improvements in loss as size rises."""
    if s < 1 or not fresh.total():
        raise ValueError("empty budget or no observations")
    blocks = [sum(1 << i for i in group) for group in groups]
    hist = Counter()
    for (x, y), count in fresh.items():
        hist[tuple((x & m).bit_count() for m in blocks), bool(y)] += count
    lengths = [len(g) for g in groups]
    rows = {}
    mass = {}
    for v in product(*(levels(t) for t in lengths)):
        free = [i for i, t in enumerate(lengths) if sum(v[i]) < t]
        if not free:
            weights = tuple(a for a, b in v)
            factor = prod(factorial(a)*factorial(b) for a, b in v)
            mass[v] = tuple(hist[weights, y]*factor for y in (False, True))
        else:
            # Sum the two disjoint extensions along one free bit.
            i = free[0]
            lo = mass[branch(v, i, 0)]
            hi = mass[branch(v, i, 1)]
            mass[v] = (lo[0]+hi[0], lo[1]+hi[1])
        a, b = mass[v]
        best = {1: (min(a, b), b > a)}
        if a and b:
            for i in free:
                left = rows[branch(v, i, 0)]
                right = rows[branch(v, i, 1)]
                for p, (nl, el, _) in enumerate(left):
                    for q, (nr, er, _) in enumerate(right):
                        size = nl+nr
                        if size > s:
                            break
                        if size not in best or el+er < best[size][0]:
                            best[size] = (el+er, (i, p, q))
        row = []
        for size, (loss, action) in sorted(best.items()):
            if not row or loss < row[-1][1]:
                row.append((size, loss, action))
        rows[v] = row

    root = ((0, 0),)*len(groups)
    normalizer = prod(factorial(t) for t in lengths)*fresh.total()
    check(sum(mass[root]) == normalizer)
    size, loss, _ = rows[root][-1]
    check(size <= s)
    return materialize(root, rows, groups), dict(
        states=len(rows), loss=loss, normalizer=normalizer, leaves=size)


def learn(n, s, words, oracle, fresh):
    groups, q = classes(n, words, oracle)
    tree, stats = grouped(groups, s, fresh)
    return tree, dict(groups=[len(g) for g in groups], queries=q, **stats)
