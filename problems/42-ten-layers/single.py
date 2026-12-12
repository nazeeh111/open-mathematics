"""One mixed layer after the initial pairs. The rows have fixed physical labels."""
from itertools import combinations
from collections import Counter
from math import comb
from projections import dual, require, read, sorts
from transfer import network


def layouts(m):
    """Necessary forward and reverse pairs, from the mixed finite difference."""
    n = 2*m
    for indices in combinations(range(n), m):
        # Membership in the row of first-layer minimum ports.
        a = [int(i in indices) for i in range(n)]
        if any(2*sum(a[:j]) < j for j in range(1, n+1)):
            continue
        required = {}
        for i in range(1, m):
            for j in range(1, m-i+1):
                z = m-i+j
                if a[z-1] != a[z]:
                    required[i, j] = a[z-1]-a[z]
        if all(len(Counter(t)) == len(required) for t in zip(*required)):
            yield "".join("A" if x else "B" for x in a), required


def single(m):
    """The m-1 positions supporting the residual interval form a power of two."""
    require((m-1) & (m-2) == 0, "expected a power of two plus one")
    layers = [tuple((i, i+m) for i in range(m))]
    for layer in read(m):
        layers.append(layer + tuple((m+i, m+j) for i, j in layer))
    layers.append(tuple(sorted((m-i, m+i-1) for i in range(1, 1+m//2))))
    g = (m-1)//2
    while g:
        layers.append(tuple((s+i, s+i+g) for s in (1, m)
                            for i in range(m-1) if i & g == 0))
        g //= 2
    return tuple(layers)


def offset(m):
    """One pair at the low end followed by two rows of length m-1."""
    low = (0,) + tuple(range(2, m+1))
    high = (1,) + tuple(range(m+1, 2*m))
    layers = [tuple(zip(low, high))]
    for layer in read(m):
        layers.append(tuple((r[i], r[j]) for r in (low, high) for i, j in layer))
    cross = [(high[0], low[1])]
    cross.extend((low[m-i], high[i]) for i in range(1, (m-1)//2+1))
    layers.append(tuple(sorted(cross)))
    g = (m-1)//2
    while g:
        layers.append(tuple((r[i+1], r[i+1+g]) for r in (low, high)
                            for i in range(m-1) if i & g == 0))
        g //= 2
    return tuple(layers)


def audit():
    for m in range(4, 10):
        a = "A" * m + "B" * m
        b = "AB" + "A" * (m-1) + "B" * (m-1)
        c = "A" * (m-1) + "B" * (m-1) + "AB"
        got = dict(layouts(m))
        require(set(got) == {a, b, c}, "layout mismatch")
        require(got[a] == {(i, i): 1 for i in range(1, m//2+1)}, "aligned pairs")
        expected = {(i, i+1): 1 for i in range(1, (m-1)//2+1)}
        expected[m-1, 1] = -1
        require(got[b] == expected, "offset pairs")
        require(got[c] == {(j, i): v for (i, j), v in expected.items()}, "reflection")
    for m in (3, 5, 9):
        q = single(m)
        require(sorts(2*m, q), "invalid single-layer merge")
        require(sum(any(i < m <= j for i, j in t) for t in q[1:]) == 1, "mixing count")
    require(q == network("single18", 18, 12), "one-layer witness")
    for m in (5, 9):
        q = offset(m)
        for p in (q, dual(q, 2*m)):
            low = {a for a, b in p[0]}
            require(sorts(2*m, p), "invalid offset merge")
            require(sum(any((i in low) != (j in low) for i, j in t) for t in p[1:]) == 1,
                    "offset mixing count")
    require(q == network("offset18", 18, 12), "offset witness")
    print(f"Single mixed layer: three surviving layouts among {comb(18, 9)//10} "
          "at width 18. Constructions checked at 6, 10 and 18.")


if __name__ == "__main__":
    audit()
