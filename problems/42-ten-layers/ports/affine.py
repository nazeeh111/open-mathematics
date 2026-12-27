"""Construct signed sums of legal networks that change one column of the truth table.

The proofs in the article are independent of these finite checks. The constructor
can grow quickly. The default replay expands the sums only on small widths.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import comb

from profiles import matching, play, require


def moves(n, x, y):
    """Transfers from x to y in one row, or None if impossible at any depth."""
    if x.bit_count() != y.bit_count():
        return None
    src = [i for i in range(n) if x >> i & 1 and not y >> i & 1]
    dst = [i for i in range(n) if y >> i & 1 and not x >> i & 1]
    row = tuple(zip(src, dst))
    return row if all(i < j for i, j in row) else None


def inversions(n, x):
    return [(i, j) for i in range(n) for j in range(i+1, n)
            if x >> i & 1 and not x >> j & 1]


@lru_cache(None)
def two(n, x):
    return tuple((a, b) for a, b in combinations(inversions(n, x), 2)
                 if not set(a).intersection(b))


def inverse(mat):
    """Check that an integer inverse exists. Use cofactors for these small matrices."""
    def minor(a, i, j):
        return [r[:j]+r[j+1:] for r in a[:i]+a[i+1:]]
    def det(a):
        if not a:
            return 1
        return sum((-1)**i * c * det(minor(a, i, 0)) for i, c in enumerate(r[0] for r in a))
    d = det(mat)
    require(abs(d) == 1, "local determinant")
    return [[(-1)**(i+j)*det(minor(mat, j, i))//d for j in range(len(mat))]
            for i in range(len(mat))]


@lru_cache(None)
def local_table(x):
    """Bit zero is the leftmost wire. The last coordinate is omitted."""
    if x == 3:
        words = (3, 5, 9, 6, 12, 10)
        a, b = (0, 2), (1, 3)
        controls = ((), ((2, 3),), ((1, 2),), ((0, 1),), ((0, 3),))
    else:
        require(x == 5, "four-wire source")
        words = (5, 9, 6, 10, 12)
        a, b = (0, 1), (2, 3)
        controls = ((), ((1, 2),), ((1, 3),), ((0, 2),))
    matrix = []
    for v in controls:
        col = [0]*len(words)
        for u, val in [((), 1), ((a,), -1), ((b,), -1), ((a, b), 1)]:
            col[words.index(play(play(x, u), v))] += val
        require(sum(col) == 0, "rectangle mass")
        matrix.append(col[:-1])
    inv = inverse(matrix)
    return a, b, controls, dict(zip(words, inv+[[0]*len(matrix)]))


def restriction(x, indices):
    return sum((x >> j & 1) << i for i, j in enumerate(indices))


def extend(row, indices):
    return tuple((indices[i], indices[j]) for i, j in row)


def combine(out, scale, terms):
    for rows, weight in terms:
        out[rows] += scale*weight


def cleaned(out):
    return tuple((k, v) for k, v in out.items() if v)


def nonstar(n, x, row):
    """Tensor products on two blocks, followed by the local four-wire operation."""
    height = (n-1).bit_length()
    out = Counter()
    word = x
    for edge in row:
        endpoints = set(edge)
        if len(row) >= 2:
            endpoints.update(row[int(edge == row[0])])
        else:
            a, b = next((a, b) for a, b in two(n, x) if endpoints.issubset(a+b))
            endpoints.update(a+b)
        indices = sorted(endpoints)
        require(len(indices) == 4, "four endpoints")
        a, b, controls, table = local_table(restriction(x, indices))
        remaining = [i for i in range(n) if i not in endpoints]
        factors = []
        for r, pair in enumerate((a, b)):
            part = sorted([indices[i] for i in pair]+remaining[r::2])
            col = restriction(x, part)
            act = tuple(part.index(indices[i]) for i in pair)
            target = play(col, (act,))
            require(col != target and len(part) <= 1 << (height-1), "partition")
            lifted = []
            for rows, weight in difference(len(part), col, target):
                padded = rows + ((),)*(height-1-len(rows))
                lifted.append((tuple(extend(ly, part) for ly in padded), weight))
            factors.append(lifted)
        after = play(word, (edge,))
        outside = tuple((i, j) for i, j in row if i not in endpoints and word >> j & 1)
        left = table[restriction(word, indices)]
        right = table[restriction(after, indices)]
        final = [(tuple(sorted(outside+extend(last, indices))), p-q)
                 for last, p, q in zip(controls, left, right) if p != q]
        for g, z in factors[0]:
            for h, t in factors[1]:
                prefix = tuple(tuple(sorted(u+v)) for u, v in zip(g, h))
                for last, c in final:
                    out[prefix+(last,)] += z*t*c
        word = after
    return cleaned(out)


def star(n, x, edge):
    """Select a single star by differences of endpoint conditions."""
    i, j = edge
    left = [r for r in range(i) if x >> r & 1]
    right = [r for r in range(j+1, n) if not x >> r & 1]
    out = Counter()
    def test(weight, a=None):
        # (I-C_edge)(I-C_a), or just I-C_edge.
        for first, sign in [((), 1)] + ([((a,), -1)] if a is not None else []):
            out[(first, ())] += weight*sign
            out[(first, (edge,))] -= weight*sign
    if right:
        t = right[-1]
        test(1, (i, t))
        if t+1 < n:
            test(-1, (i, t+1))
    elif left:
        s = left[0]
        test(1, (s, j))
        if s:
            test(-1, (s-1, j))
    elif i+1 == j:
        test(1)
        if i:
            test(-1, (i-1, j))
        if j+1 < n:
            test(-1, (i, j+1))
    elif x >> (i+1) & 1:
        test(1, (i+1, j))
        if i:
            test(-1, (i-1, j))
    else:
        test(1, (i, i+1))
        if j+1 < n:
            test(-1, (i, j+1))
    # Only single-column corrections on nonstars are now necessary.
    initial = tuple(out.items())
    pad = ((),)*((n-1).bit_length()-2)
    out = Counter({rows+pad: weight for rows, weight in initial})
    for u in range(1 << n):
        if not two(n, u) or not u >> i & 1 or u >> j & 1:
            continue
        amount = sum(c for (first, last), c in initial
                     if not last and play(u, first) == u and len(first) <= 1)
        if amount:
            combine(out, -amount, nonstar(n, u, (edge,)))
    return cleaned(out)


@lru_cache(None)
def difference(n, x, y):
    """Return a sum of operators taking x to [x]-[y] and all other inputs to 0."""
    row = moves(n, x, y)
    require(row is not None and row, "input and output")
    if n == 2:
        return ((((),), 1), ((row,), -1))
    if two(n, x):
        return nonstar(n, x, row)
    return star(n, x, row[0])


def audit(n):
    """Verify integer identities on every binary input and every target."""
    depth = (n-1).bit_length()
    eligible = entries = support = 0
    @lru_cache(None)
    def transition(row):
        matching(n, row)
        return [play(z, row) for z in range(1 << n)]
    for x in range(1 << n):
        for y in range(1 << n):
            if not moves(n, x, y):
                continue
            expansion = difference(n, x, y)
            count = Counter()
            for rows, weight in expansion:
                require(len(rows) == depth, "depth")
                maps = [transition(row) for row in rows]
                for z in range(1 << n):
                    output = z
                    for layer in maps:
                        output = layer[output]
                    count[z, output] += weight
            require(cleaned(count) and dict(cleaned(count)) == {(x, x): 1, (x, y): -1},
                    ("identity", n, x, y))
            eligible += 1
            entries += len(expansion)
            support = max(support, len(expansion))
    require(eligible == comb(2*n+2, n+1)//(n+2)-(1 << n), "interval count")
    difference.cache_clear()
    two.cache_clear()
    return eligible, entries, support


if __name__ == "__main__":
    for width in range(2, 7):
        print("affine", width, *audit(width), flush=True)
