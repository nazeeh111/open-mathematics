"""Exact cone intersections and coefficient tests for the interior product.

A ray is a tuple of nonnegative integers, one per delay.  Exponents are
represented by their values on every ray.  No floating point arithmetic.
"""
from functools import lru_cache
from itertools import chain
from math import gcd, prod


def intersect(rays, values):
    """Restrict to the zero set of a linear form with the given ray values."""
    pos = [(r, v) for r, v in zip(rays, values, strict=True) if v > 0]
    neg = [(r, -v) for r, v in zip(rays, values) if v < 0]
    if not pos and not neg:
        return rays
    if not pos or not neg:
        # The form has a strict sign at every strictly positive point.
        return ()
    candidates = {r for r, v in zip(rays, values) if not v}
    for x, a in pos:
        for y, b in neg:
            z = tuple(b*i+a*j for i, j in zip(x, y))
            g = gcd(*z)
            candidates.add(tuple(t//g for t in z))
    # Remove rays whose support strictly contains that of another ray.
    minimal = []
    for mask, z in sorted((sum(1 << i for i, t in enumerate(r) if t), r)
                          for r in candidates):
        if not any(m & mask == m for m, _ in minimal):
            minimal.append((mask, z))
    result = tuple(z for _, z in minimal)
    return result if all(any(row) for row in zip(*result)) else ()


def initial(n, equations):
    rays = tuple(tuple(int(i == j) for i in range(n)) for j in range(n))
    for row in equations:
        assert len(row) == n
        rays = intersect(rays, [sum(i*j for i, j in zip(v, row)) for v in rays])
        if not rays:
            break
    return rays


@lru_cache(maxsize=16384)
def packing(rays):
    """One digit per ray. All subset sums fit below its reserved high bit."""
    bits = max(map(sum, rays)).bit_length()+1
    steps = tuple(1 << (i*bits) for i in range(len(rays)))
    high = sum(steps) << (bits-1)
    gaps = tuple(sum(c*d for c, d in zip(row, steps)) for row in zip(*rays))
    return bits, high, gaps


def unpack(x, rays):
    bits = packing(rays)[0]
    mask = (1 << bits)-1
    return tuple((x >> (j*bits)) & mask for j in range(len(rays)))


def column(word, gaps, modulus=0):
    """First column of the product of integer rotations with the given gaps."""
    assert len(gaps)+1 == len(word)
    a, b = {0: 1}, {}
    for (x, y), t in zip(reversed(word), chain((0,), reversed(gaps))):
        u = {j: y*c for j, c in a.items()}
        v = {j: x*c for j, c in a.items()}
        for j, c in b.items():
            k = j+t
            u[k] = u.get(k, 0)-x*c
            v[k] = v.get(k, 0)+y*c
        if modulus:
            a = {j: c % modulus for j, c in u.items() if c % modulus}
            b = {j: c % modulus for j, c in v.items() if c % modulus}
        else:
            a = {j: c for j, c in u.items() if c}
            b = {j: c for j, c in v.items() if c}
    return a, b


def comparable(x, y, high):
    # Subtract separately in each digit. The pad prevents borrowing.
    return ((x | high)-y) & high == high or ((y | high)-x) & high == high


@lru_cache(maxsize=32768)
def collisions(rays, support):
    """Pick one offending term and allow every possible collision partner."""
    high = packing(rays)[1]
    best = None
    for entries in support:
        for x in entries:
            choices = []
            for y in entries:
                if comparable(x, y, high):
                    continue
                choices.append(y)
                if best and len(choices) >= len(best):
                    break
            if not choices:
                return ()
            if best is None or len(choices) < len(best):
                key, best = x, choices
    assert best
    out = set()
    for y in best:
        vals = [u-v for u, v in zip(unpack(key, rays), unpack(y, rays))]
        child = intersect(rays, vals)
        assert child != rays
        if child:
            out.add(child)
    return tuple(sorted(out))


@lru_cache(maxsize=32768)
def force(rays, start, word, modulus):
    gaps = packing(rays)[2][start:start+len(word)-1]
    a, b = column(word, gaps, modulus)
    if not a and not b:
        return (rays,)
    bad = tuple(sorted((tuple(sorted(v)) for v in (a, b) if v), key=len))
    return tuple(sorted({success for child in collisions(rays, bad)
                         for success in force(child, start, word, modulus)}))


def residual(rays, word, constraints):
    states = {rays}
    for a, b, q in constraints:
        local = tuple((x % q, y % q) for x, y in word[a:b+1])
        states = {child for r in states for child in force(r, a, local, q)}
        if not states:
            break
    return sorted(states)


def evaluation(word, modulus):
    """Divisibility of the two entries at z = 1."""
    a, b = 1, 0
    for u, d in word:
        a, b = (a*d-b*u) % modulus, (b*d+a*u) % modulus
    return a == b == 0


def signed(magnitudes, relations):
    links = [[] for _ in magnitudes]
    for a, b, s in relations:
        assert a < b
        links[b].append((a, s))

    def walk(signs):
        i = len(signs)
        if i == len(magnitudes):
            yield tuple((z*t.numerator, t.denominator) for z, t in zip(signs, magnitudes))
            return
        for x in ((1,) if i == 0 else (1, -1)):
            if all(signs[j]*s == x for j, s in links[i]):
                yield from walk(signs+(x,))

    yield from walk(())


@lru_cache(maxsize=256)
def projected(upper, lower, p=17, length=170):
    """Check all residues of the generating-ray coefficients and first delay."""
    from itertools import product
    assert length % p == 0 and length < 256
    assert upper and lower and len(upper)+len(lower) == length//2
    one = [1 << (8*j) for j in range(p)]
    paired = [one[j]+one[p-1-j] for j in range(p)]
    full = (length//p)*sum(one)
    for v in product(range(p), repeat=len(upper[0])):
        dot = lambda t: sum(i*j for i, j in zip(t, v)) % p
        a = sum(paired[dot(t)] for t in upper)
        b = [dot(t) for t in lower]
        for shift in range(p):
            if a+sum(paired[(i+shift) % p] for i in b) == full:
                return True
    return False


def finish(rays, word, denominator):
    a, b = column(word, packing(rays)[2])
    v = [abs(x) for row in (a, b) for x in row.values()]
    assert denominator == prod(d for u, d in word)
    assert sum(x*x for x in v) == 85*denominator**2
    if len(v)+v.count(denominator) < 170:
        return "terms"
    if any(t != denominator for t in v):
        raise AssertionError("unresolved nonternary product")
    assert len(rays) == 3
    # Each free scale is the length of a delay in this surviving list.
    for i in range(3):
        assert any(col == tuple(int(i == j) for j in range(3)) for col in zip(*rays))
    upper, lower = (tuple(sorted(unpack(x, rays) for x in row)) for row in (a, b))
    assert not projected(upper, lower), "surviving projection"
    return "projection"
