"""Check affine exclusions in low ranks and a deficiency-one example over F5."""

from itertools import combinations, product


def dot(v, w):
    return sum(a * b for a, b in zip(v, w)) % 5


def projective(n):
    return [v for v in product(range(5), repeat=n) if next((x for x in v if x), 0) == 1]


def failures(vs, fs):
    return [
        [sum(1 << i for i, f in enumerate(fs) if dot(v, f) == b) for b in range(5)]
        for v in vs
    ]


def small_ranks(n):
    # Normalize the vector and forbidden value together. Equal pairs can
    # be merged without changing the solution set.
    fs = list(product(range(5), repeat=n))
    vs = projective(n)
    bad = [mask for row in failures(vs, fs) for mask in row]
    groups = [31 << (5 * j) for j in range(len(vs))]
    counts = []
    for k in range(2 * n + 2):
        total, least = 0, len(fs)
        for indices in combinations(range(len(bad)), k):
            bits = sum(1 << i for i in indices)
            if any((bits & g).bit_count() > 3 for g in groups):
                continue
            excluded = 0
            for i in indices:
                excluded |= bad[i]
            left = len(fs) - excluded.bit_count()
            assert left > 0, indices
            total += 1
            least = min(least, left)
        counts.append((total, least))
    print(
        "rank",
        n,
        "systems and min solutions by length",
        counts,
        "total",
        sum(t for t, _ in counts),
    )
    if n == 2:
        # One more unit of surplus gives a genuine obstruction.
        assert not any(all(dot(v, f) for v in vs) for f in fs)


def reduce_rows(rows):
    a = [list(row) for row in rows]
    pivots = []
    for j in range(len(a[0])):
        i = len(pivots)
        k = next((k for k in range(i, len(a)) if a[k][j]), None)
        if k is None:
            continue
        a[i], a[k] = a[k], a[i]
        inv = pow(a[i][j], -1, 5)
        a[i] = [(x * inv) % 5 for x in a[i]]
        for k in range(len(a)):
            if k != i:
                a[k] = [(x - a[k][j] * y) % 5 for x, y in zip(a[k], a[i])]
        pivots.append(j)
    return pivots, a


def rank(rows):
    return len(reduce_rows(rows)[0])


def dual(m):
    pivots, a = reduce_rows(zip(*m))
    free = [j for j in range(len(m)) if j not in pivots]
    return [
        tuple(-a[pivots.index(i)][j] % 5 if i in pivots else int(i == j) for j in free)
        for i in range(len(m))
    ]


def coefficient(e, s):
    # Multiply in the box ring, truncating each fifth power.
    r = len(e[0])
    p = {(0,) * r: 1}
    for v, t in zip(e, s):
        for _ in range(t):
            q = {}
            for x, c in p.items():
                for i, u in enumerate(v):
                    if u and x[i] < 4:
                        y = x[:i] + (x[i] + 1,) + x[i + 1 :]
                        q[y] = (q.get(y, 0) + c * u) % 5
            p = q
    return p.get((4,) * r, 0)


def dual_probe():
    m = [(1, x, y, (x * x - 2 * y * y) % 5) for x, y in product(range(3), repeat=2)]
    assert rank(m) == 4 and all(rank(t) == 3 for t in combinations(m, 3))
    assert max(sum(dot(v, f) == 0 for v in m) for f in projective(4)) == 5
    e = dual(m)
    assert rank(e) == 5 and all(
        dot(c, row) == 0 for c in list(zip(*m)) for row in zip(*e)
    )
    for k in range(1, 10):
        assert all(k <= 2 * rank(t) - 1 for t in combinations(e, k))
    missed = min(sum(dot(v, f) != 0 for v in e) for f in projective(5))
    assert missed == 4
    for pair in combinations(range(9), 2):
        s = tuple(2 + (j in pair) for j in range(9))
        if rank([v for j, v in enumerate(e) if j not in pair]) < 5:
            continue
        c = coefficient(e, s)
        if c:
            break
    else:
        raise AssertionError("No coefficient in the tested pattern")
    # Independent field sum detects the top monomial in degree 20.
    total = 0
    for x in product(range(5), repeat=5):
        val = 1
        for v, t in zip(e, s):
            val = val * pow(dot(v, x), t, 5) % 5
        total += val
    assert (-total) % 5 == c
    attained = {(0,) * 5}
    for v in e:
        attained = {
            tuple((x + t * y) % 5 for x, y in zip(z, v))
            for z in attained
            for t in range(1, 5)
        }
    assert len(attained) == 5**5
    print(
        "rank 4 input, rank 5 quotient, min missed",
        missed,
        "s",
        s,
        "coefficient",
        c,
        "attained",
        len(attained),
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    small_ranks(1)
    small_ranks(2)
    dual_probe()
