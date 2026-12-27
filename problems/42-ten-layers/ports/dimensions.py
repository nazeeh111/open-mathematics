"""Check the rank computation in the article directly at width eighteen."""
from collections import Counter
from itertools import combinations, product
from math import comb

from audit import independent
from first import both_ends, dimension
from profiles import anchor, block_form, names, pattern, play, require


def local_endings(n):
    """All choices touching at most two edges of the penultimate matching."""
    yield (), ()
    for i in range(n-1):
        yield (), ((i, i+1),)
    for k in range(1, n):
        for a, b in product((1, 2), repeat=2):
            if k < a or k+b > n:
                continue
            f = tuple((s, s+1) for s, t in ((k-a, a), (k, b)) if t == 2)
            for i in range(k-a, k):
                for j in range(k, k+b):
                    yield ((i, j),), f
    for k in range(2, n-1):
        f = ((k-1, k),)
        for a, b in product((1, 2), repeat=2):
            if k-1 < a or k+1+b > n:
                continue
            links = tuple((s, s+1) for s, t in ((k-1-a, a), (k+1, b)) if t == 2)
            for i in (k-1, k):
                yield ((k-1-a, i), (2*k-1-i, k+b)), f+links


def last_rank(n):
    data = [(pattern(n, *key), anchor(n, key[0])) for key in names(n)]
    rows = []
    for v, f in local_endings(n):
        require(block_form(n, v, f), "local suffix")
        rows.append([1]+[int(play(play(x, v), f) == q) for x, q in data])
    return independent(rows)


def subsets(m, r):
    return list(combinations(range(m), r))


def attainable(zeros, target):
    """Compare the ordered positions of the zero bits."""
    return all(i >= j for i, j in zip(zeros, target))


def restricted_rows(m, k, y):
    """Keep the left zero sets that allow all maximal right zero sets."""
    r = k//2
    target = tuple(i for i in range(2*m) if not y >> i & 1)
    require(len(target) == k, "level")
    # The smallest right set gives the strongest condition.
    right = tuple(range(m, m+r))
    return tuple(s for s in subsets(m, k-r) if attainable(s+right, target))


def dimensions(m):
    """Check row restrictions at levels up to m. Reflection supplies the rest."""
    n = 2*m
    count = Counter()
    ranks = {}
    for key in names(n):
        k, h, _, _ = key
        if k > m:
            continue
        z = restricted_rows(m, k, pattern(n, *key))
        r = k//2
        # On columns indexed by r-subsets we can add the constant row.
        if (r, z) not in ranks:
            indices = list(map(set, subsets(m, r)))
            rows = [[int(t.issubset(s)) for t in indices] for s in z]
            rows.append([1]*len(indices))
            ranks[r, z] = independent(rows)
        missing = comb(m, r)-ranks[r, z]
        require(missing == int(k == 2 and h == 2), ("missing ranks", key))
        count[k] += dimension(m, k) - missing*(m-1)
    # A word outside all block endings that can follow every maximal source.
    dead = anchor(n, m) ^ (1 << (m-4)) ^ (1 << m)
    require(len(restricted_rows(m, m, dead)) == comb(m, m//2), "constant direction")
    return dimension(m, m)+sum(c*(2 if k < m else 1) for k, c in count.items())


def audit():
    require([last_rank(n) for n in range(5, 19)] == [13*n-42 for n in range(5, 19)],
            "last two layers")
    for m in (8, 9):
        result = dimensions(m)
        require(result == both_ends(m)-4*(m-1), "joint dimension")
        print("Dimension", 2*m, result, flush=True)


if __name__ == "__main__":
    audit()
