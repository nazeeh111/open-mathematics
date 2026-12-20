"""Integer decomposition used to synchronize several transversals."""
from collections import Counter
from itertools import product

def neg(v):
    return tuple(-a for a in v)


def shape(a, b, c):
    assert all(x + y + z == 0 for x, y, z in zip(a, b, c))
    return tuple(sorted([a, b, c]))


def frequencies(P):
    out = Counter()
    for key, size in P.items():
        for v in key:
            out[v] += size
    return out


def product_numerators(s):
    choices = [(a, b, -a-b) for a in (-1, 0, 1) for b in (-1, 0, 1) if abs(a+b) <= 1]
    out = Counter()
    for rows in product(choices, repeat=s):
        w = 2 ** rows.count((0, 0, 0))
        a, b, c = zip(*rows)
        out[shape(a, b, c)] += w
    return out


def signed(v, triples=False):
    """Fill an integral discrepancy of zero vector sum, allowing signed coefficients."""
    s = len(next(iter(v)))
    zero = (0,) * s
    bag = Counter()

    def split(u, count):
        if not count:
            return
        h = [i for i, a in enumerate(u) if a]
        if not h:
            bag[(zero,)] += count
        elif len(h) == 1:
            # Pair the two opposite unit vectors after all expansions.
            left[u] += count
        else:
            a = tuple(x if i == h[0] else 0 for i, x in enumerate(u))
            b = tuple(x-y for x, y in zip(u, a))
            bag[shape(u, neg(a), neg(b))] += count
            bag[shape(a, neg(a), zero)] -= count
            bag[shape(b, neg(b), zero)] -= count
            bag[(zero,)] += 2 * count
            split(a, count)
            split(b, count)
    left = Counter()
    for u, count in v.items():
        split(u, count)
    for u in left:
        assert left[u] == left[neg(u)]
        if u > neg(u):
            bag[shape(u, neg(u), zero)] += left[u]
            bag[(zero,)] -= left[u]
    if triples:
        assert bag[(zero,)] % 3 == 0
    return bag


def represent(N, variant=0):
    """Return None if this particular rounding does not work at a small size."""
    s = len(next(iter(N)))
    z = (0,) * s
    weights = product_numerators(s)
    total = sum(N.values())
    scale = total
    K = 3 * 8**s
    bag = Counter()
    for t in weights:
        if t == (z, z, z):
            continue
        bag[t] = (scale * weights[t]) // K
    bag[(z,)] = (scale * 2**s) // (8**s)
    if variant:
        # Recenter or round to nearest for smaller examples. Only the
        # checked integer decomposition below can be returned.
        approx = Counter({key: v*scale/K for key, v in weights.items()})
        for _ in range(variant-1):
            have = frequencies(approx)
            for key in approx:
                ratio = 1.
                for x in key:
                    ratio *= N[x] / max(have[x], 1.e-9)
                approx[key] *= ratio ** (1./3.)
        bag = Counter({t: round(w) for t, w in approx.items()})
        bag[(z,)] = 3*bag.pop((z, z, z))
    residual = N.copy()
    residual.subtract(frequencies(bag))
    bag.update(signed(residual))
    size = frequencies(bag)
    assert size == N
    if min(bag.values()) < 0:
        return None
    return +bag


def test():
    from random import Random
    rng = Random(357)
    for s in range(1, 6):
        P = product_numerators(s)
        assert sum(P.values()) == 8**s
        N = frequencies(P)
        for v in product((-1, 0, 1), repeat=s):
            assert N[v] == 3 * 2**(s+v.count(0))
        # Test both signs in the integer decomposition identity.
        for _ in range(24):
            v = Counter()
            for i in range(32):
                w = rng.choice(list(P))
                t = rng.randrange(-5000, 5001)
                for x in w:
                    v[x] += t
            b = signed(v, True)
            assert frequencies(b) == v
        A = Counter({v: n * 10**8 for v, n in N.items()})
        for _ in range(100):
            A.update(rng.choice(list(P)))
        assert represent(A) is not None
    print("Product marginals and signed lattice repairs verified through dimension 5")


if __name__ == "__main__":
    test()
