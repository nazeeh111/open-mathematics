"""Check the fourth moment, projection and homogenization of labelled lists."""

from collections import Counter
from itertools import combinations, product
from math import comb, perm

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def rank(vs, p):
    pivots = {}
    for v in vs:
        v = list(v)
        for i, c in enumerate(v):
            if c:
                if i in pivots:
                    v[:] = [(a - c * b) % p for a, b in zip(v, pivots[i])]
                else:
                    pivots[i] = [x * pow(c, -1, p) % p for x in v]
                    break
    return len(pivots)


def excess(vs, p):
    # Subset characterization by taking the span of a chosen subset.
    return max(
        k - 2 * rank(sub, p) for k in range(len(vs) + 1) for sub in combinations(vs, k)
    )


def normalize(v, p):
    d = pow(next(x for x in v if x % p), -1, p)
    return tuple(x * d % p for x in v)


def project(v, l, p):
    k = l.index(1)
    return tuple((x - v[k] * a) % p for j, (x, a) in enumerate(zip(v, l)) if j != k)


def test_strict(p, n):
    unit = tuple(tuple(int(i == j) for i in range(n)) for j in range(n))
    all_v = list(product(range(p), repeat=n))
    proj = [v for v in all_v if any(v) and v == normalize(v, p)]
    other = [v for v in proj if v not in unit]
    vals = {v: tuple(sum(a * b for a, b in zip(v, f)) % p for f in all_v) for v in proj}
    # In rank 3 the kernels of projective functionals are all the planes.
    in_plane = {
        v: sum(
            1 << i
            for i, f in enumerate(proj)
            if sum(a * b for a, b in zip(v, f)) % p == 0
        )
        for v in proj
    }
    allowed = {
        (v, b): sum(1 << i for i, f in enumerate(all_v) if all(f) and vals[v][i] != b)
        for v in other
        for b in range(p)
    }
    for e in range(1, p - 3):
        m = 2 * n + e
        stats = Counter()
        for rest in combinations(other, n + e):
            vs = unit + rest
            if n == 3:
                planes = Counter(
                    i for v in vs for i in range(len(proj)) if in_plane[v] >> i & 1
                )
                if max(planes.values()) > 3:
                    continue
                triples = [
                    tuple(v for v in vs if in_plane[v] >> i & 1)
                    for i, k in planes.items()
                    if k == 3
                ]
            else:
                triples = list(combinations(vs, 3))
            stats["lists"] += 1
            stats["triples"] += len(triples)
            for triple in triples:
                a, b, c = triple
                for l in proj:
                    if l in vs or (
                        n == 3 and not (in_plane[l] & in_plane[a] & in_plane[b])
                    ):
                        continue
                    images = {v: normalize(project(v, l, p), p) for v in vs}
                    assert images[a] == images[b] == images[c]
                    kept = tuple(images[v] for v in vs if v != b and v != c)
                    assert len(kept) == m - 2 and rank(kept, p) == n - 1
                    assert (
                        max(0, len(kept) - 2 * (n - 1), max(Counter(kept).values()) - 2)
                        == e
                    )
                    if stats["projections"] < 3:
                        assert excess(kept, p) == e
                        for f in all_v:
                            if sum(x * y for x, y in zip(f, l)) % p == 0:
                                ok = [
                                    sum(x * y for x, y in zip(f, v)) % p != 0
                                    for v in vs
                                ]
                                assert all(ok) == all(
                                    q for q, v in zip(ok, vs) if v != b and v != c
                                )
                    stats["projections"] += 1
            # Translating makes all basis offsets zero. Enumerate the rest.
            masks = [tuple(allowed[v, b] for b in range(p)) for v in rest]
            for choice in product(*masks):
                mask = choice[0]
                for a in choice[1:]:
                    mask &= a
                assert mask, (p, n, vs, choice)
                stats["offsets"] += 1
            # Sample actual lifts. Compute maxima by all labelled subsets.
            if stats["lists"] <= 8 or stats["lists"] % 500 == 0:
                assert excess(vs, p) == e
                for j in range(m):
                    assert excess(vs[:j] + vs[j + 1 :], p) == e - 1
                for bs in [
                    (0,) * len(rest),
                    (1,) + (0,) * (len(rest) - 1),
                    (1,) * len(rest),
                    tuple(i % p for i in range(len(rest))),
                ]:
                    lifted = tuple(
                        v + ((-b) % p,) for v, b in zip(vs, (0,) * n + bs)
                    ) + ((0,) * n + (1,),)
                    assert excess(lifted, p) == e - int(any(bs))
                    stats["lift_checks"] += 1
        print("strict", p, n, e, dict(stats), flush=True)


def test_moment(q, d):
    # A family of actual covers of rank 4 with dependent quadruples.
    if q == 4:
        # F_4 = F_2[t]/(t^2+t+1), t represented by 2.
        def mul(a, b):
            return (a if b & 1 else 0) ^ (
                (a << 1) ^ (7 if a & 2 else 0) if b & 2 else 0
            )

        def add(a, b):
            return a ^ b

        def norm(x, y):
            return add(add(mul(x, x), mul(x, y)), mul(2, mul(y, y)))
    else:

        def mul(a, b):
            return (a * b) % q

        def add(a, b):
            return (a + b) % q

        def norm(x, y):
            return (x * x - d * y * y) % q

    vs = [(1, x, y, norm(x, y)) for x, y in product(range(q), repeat=2)] + [
        (0, 0, 0, 1)
    ]
    m = len(vs)
    hist = Counter()
    for a, b, c, e in product(range(q), repeat=4):
        hits = sum(
            add(add(a, mul(x, b)), add(mul(y, c), mul(z, e))) == 0
            for _, x, y, z in vs[:-1]
        ) + (e == 0)
        hist[hits] += 1
    assert min(hist) > 0
    for j in range(1, 5):
        obs = sum(count * perm(k, j) for k, count in hist.items())
        iid = perm(m, j) * q ** (4 - j)
        # Equality up to j=3 forces independence of every triple.
        assert obs == iid if j < 4 else obs > iid

    def P(k):
        return (k - 1) * (k - 3) * (k - 4)

    Q = sum(c * (m - k) * P(k) for k, c in hist.items())
    F = lambda a: perm(a, 3) - 5 * q * perm(a, 2) + 12 * q * q * (a - q)
    assert 0 <= Q < m * (q - 1) * F(m - 1)
    print(
        "moment cover",
        q,
        m,
        sorted(hist.items()),
        "weighted sum",
        Q,
        "iid sum",
        m * (q - 1) * F(m - 1),
        flush=True,
    )


def test_constants():
    for q in range(4, 55):

        def F(a, q=q):
            return perm(a, 3) - 5 * q * perm(a, 2) + 12 * q * q * (a - q)

        for m in range(1, 2 * q + 4):
            lhs = sum(
                comb(m, k) * (q - 1) ** (m - k) * (m - k) * (k - 1) * (k - 3) * (k - 4)
                for k in range(m + 1)
            )
            assert q**4 * lhs == q**m * m * (q - 1) * F(m - 1)
            assert (lhs < 0) == (m <= 2 * q + 1)
            assert (
                F(m) - F(m - 1)
                == 3 * (m - 1) ** 2 - (10 * q + 3) * (m - 1) + 12 * q * q
            )
        assert F(2 * q) == -2 * q * (q - 2) and F(2 * q + 1) == 2 * q * (q - 1)
    print("direct binomial sums OK, q=4..54 (integer parameter), m=1..2q+3")
    for p in (7, 11, 13, 17, 19):
        n = (p + 7) // 2
        h = (p - 1) // 2
        x, y = 2 * n + p - 5, n + p - 5
        delta = h**x - p**y
        assert delta > 0 and h * h > p
        print("prime, n0, exponents, difference", p, n, x, y, delta)
    assert 23 * 11**4 > 23**4
    print("large prime endpoint difference", 23 * 11**4 - 23**4)


if __name__ == "__main__":
    test_constants()
    for q, d in ((4, None), (5, 2), (7, 3)):
        test_moment(q, d)
    for p, n in ((5, 2), (7, 2), (5, 3)):
        test_strict(p, n)
    print("All checks passed")
