"""Partition polynomials at the two vertices in the zero example."""
from functools import cache
from itertools import combinations, permutations
from math import factorial
from pathlib import Path
import sys


def coefficients(edges):
    def buckets(part):
        out = {}
        for mask in range(1 << len(part)):
            boundary = 0
            for i, (x, y) in enumerate(part):
                if mask >> i & 1:
                    boundary ^= (1 << x) ^ (1 << y)
            out.setdefault(boundary, []).append(mask)
        return out

    half = len(edges)//2
    a, b = buckets(edges[:half]), buckets(edges[half:])
    even = sorted(i+(j << half) for t, z in a.items() for i in z for j in b.get(t, []))
    assert len(set(even)) == len(even) == 1 << (len(edges)//2+1)

    @cache
    def count(m):
        if m == 0:
            return [1]
        z = [0]
        for f in even:
            if f > m:
                break
            if f & m == f and f & m & -m:
                for i, x in enumerate(count(m ^ f), 1):
                    if i == len(z):
                        z.append(0)
                    z[i] += x
        return z

    a = count((1 << len(edges))-1)[1:]
    c = sum((-1)**i*factorial(i)*x for i, x in enumerate(a))
    return a + [c]


def responses(edges, ends, expected):
    rows = [coefficients(edges + [(9, i) for i in ends])]
    for i in range(1, 4):
        new = [(ends[0], ends[i]), tuple(j for j in ends[1:] if j != ends[i])]
        rows.append(coefficients(edges + new))
    for row in rows:
        assert "&" + "&".join(map(str, row)) + r"\\" in expected
    k, *sm = (row[-1] for row in rows)
    assert (sum(sm)-k) % 2 == 0
    a = (sum(sm)-k)//2
    return a, [a-b for b in sm]


def graph(edges):
    adj = [set() for _ in range(18)]
    for x, y in edges:
        assert x != y and x not in adj[y]
        adj[x].add(y)
        adj[y].add(x)
    assert all(len(s) == 4 for s in adj)
    assert all(not (adj[x] & adj[y]) for x, y in edges)
    for d in (0, 1, 2):
        for cut in combinations(range(18), d):
            allowed = set(range(18)) - set(cut)
            seen = {min(allowed)}
            while True:
                add = set().union(*(adj[x] for x in seen)) & allowed - seen
                if not add:
                    break
                seen.update(add)
            assert seen == allowed
    # A second proof of strength by two induced trees.
    tree = {0, 1, 2, 5, 6, 9, 10, 12, 14}
    for part in (tree, set(range(18))-tree):
        assert sum(len(adj[i] & part) for i in part) == 2*len(part)-2
        seen = {min(part)}
        for _ in part:
            seen |= set().union(*(adj[x] for x in seen)) & part
        assert seen == part


def main(text):
    p = [(i, 4+j) for i in range(4) for j in range(5) if i != j-1]
    w = ([(0, i) for i in [1, 2, 7, 8]] +
         [(i, j) for i, j in combinations(range(1, 9), 2) if (j-1)//2 == (i-1)//2+1])
    a, b = responses(p, [5, 6, 7, 8], text)
    x, y = responses(w, [1, 2, 7, 8], text)
    assert all(a*x == sum(i*j for i, j in zip(b, order)) for order in permutations(y))
    edges = p + [(i+9, j+9) for i, j in w]
    # Symmetry of P permits any permutation of the four links.
    for ends in permutations([10, 11, 16, 17]):
        adj = dict(zip(ends, [5, 6, 7, 8]))
        mapping = {i: adj[j] for i, j in zip([5, 6, 7, 8], [10, 11, 16, 17])}
        mapping.update({i: mapping[i+5]-5 for i in range(4)})
        assert set((mapping.get(i, i), mapping.get(j, j)) for i, j in p) == set(p)
    graph(edges + [(5, 10), (6, 11), (7, 16), (8, 17)])
    print("Checked eight partition polynomials, the splice, its graph hypotheses and two induced trees.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).read_text())
