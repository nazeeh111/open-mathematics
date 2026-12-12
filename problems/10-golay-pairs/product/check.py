"""Finite controls for the inverse product and odd-side theorems.

Run with ordinary Python 3.10 or newer. No table or external package is
read. A bit at i means a chosen site in a mask or a negative sign in a
binary row. Ordered pairs are never identified under any symmetry.
"""
from collections import Counter, defaultdict
from itertools import product

if not __debug__:
    raise RuntimeError("do not disable assertions")


def full(n):
    return (1 << n) - 1


def bits(x):
    while x:
        yield (x & -x).bit_length() - 1
        x &= x - 1


def reverse(x, n):
    return int(f"{x:0{n}b}"[::-1], 2)


def mirrors(n):
    assert n % 2 == 0
    for left in range(1 << (n // 2)):
        yield left | reverse(full(n // 2) ^ left, n)


def unit(a, n):
    b = full(n)
    while b:
        while a.bit_length() >= b.bit_length():
            a ^= b << (a.bit_length() - b.bit_length())
        a, b = b, a
    return a == 1


def correlations(x, n):
    return tuple(n - d - 2 * (((x >> d) ^ x) & full(n-d)).bit_count()
                 for d in range(1, n))


def pairs(n):
    # Direct enumeration, independent of both mask reductions.
    table = defaultdict(list)
    for x in range(1 << n):
        table[correlations(x, n)].append(x)
    for corr, xs in list(table.items()):
        yield from product(xs, table.get(tuple(-c for c in corr), ()))


def masks(x, y, n):
    return full(n) ^ x ^ y, full(n) ^ x ^ reverse(y, n)


def split(x, y, n):
    # Actual integer signs at occupied sites.
    c = [1 - 2 * (x >> i & 1) for i in range(n)]
    d = [1 - 2 * (y >> i & 1) for i in range(n)]
    return ([(a+b)//2 for a, b in zip(c, d)],
            [(a-b)//2 for a, b in zip(c, d)][::-1])


def recover(supports, neg, n):
    # U,V partition the occupied sites S. "neg" specifies all their signs.
    u, v = supports
    s = u | v
    reflected = reverse(neg ^ v, n)
    return neg | reflected, neg | (reflected ^ (full(n) ^ s))


def make_product(first, second, l, m, flip):
    c, d = split(*first, l)
    b, a = split(*second, m)
    b0 = [(s+t)//2 for s, t in zip(b, a)]
    b1 = [(s-t)//2 for s, t in zip(b, a)]
    e = [d[i]*b0[j] - c[i]*b1[j] for j in range(m) for i in range(l)]
    f = [flip*(c[i]*b0[~j] + d[i]*b1[~j]) for j in range(m) for i in range(l)]
    p = [s+t for s, t in zip(e, f)]
    r = [s-t for s, t in zip(e, f)][::-1]
    out = []
    for sign in (1, -1):
        row = [a+sign*b for a, b in zip(p, r)]
        assert set(row) <= {-1, 1}
        out.append(sum(1 << i for i, a in enumerate(row) if a == -1))
    return tuple(out)


def signing_space(n, s, t):
    # Every lag equation uses all pairs at that ordinary distance, including
    # collisions of different coordinate differences. A negative term
    # contributes its two sign bits to the parity of the number of negatives.
    u, v = s & ~t, s & t
    pivots = {}
    tests = []
    for d in range(1, n):
        left = (u & (u >> d)) | (v & (v >> d))
        if not left:
            continue
        if left.bit_count() % 2:
            return
        target = left.bit_count() // 2
        tests.append((d, left, target))
        eq, w = left ^ (left << d), target & 1
        while eq:
            lead = eq.bit_length()-1
            if lead not in pivots:
                pivots[lead] = eq, w
                break
            row, val = pivots[lead]
            eq ^= row
            w ^= val
        else:
            if w:
                return

    free = sorted(set(bits(s)) - set(pivots))
    assert len(free) <= 12
    for word in range(1 << len(free)):
        z = sum(1 << free[k] for k in bits(word))
        for i in sorted(pivots):
            row, val = pivots[i]
            if (z & row).bit_count() % 2 != val:
                z |= 1 << i
        if all(((z ^ (z >> d)) & left).bit_count() == target
               for d, left, target in tests):
            xy = recover((u, v), z, n)
            assert masks(*xy, n) == (s, t)
            assert all(a+b == 0 for a, b in zip(*(correlations(x, n) for x in xy)))
            yield xy
        else:
            yield None


def test_product(l, m, expected):
    n = l*m
    forward = Counter(make_product(a, b, l, m, sign)
                      for a, b, sign in product(pairs(l), pairs(m), (-1, 1)))
    assert len(forward) == expected
    assert all(c == 8 for c in forward.values())
    backward = set()
    selectors = assignments = 0
    for a in mirrors(l):
        if not unit(a, l):
            continue
        s = sum(a << (l*j) for j in range(m))
        if n == 100:
            partners = (sum(full(l) << (l*j) for j in bits(b))
                        for b in mirrors(m) if unit(b, m))
        else:
            # Do not assume the block form for the other mask.
            partners = mirrors(n)
        for t in partners:
            selectors += 1
            for xy in signing_space(n, s, t):
                assignments += 1
                if xy is not None:
                    assert xy not in backward
                    backward.add(xy)
    assert backward == set(forward)
    if n == 100:
        assert selectors == 576 and assignments == 65536
    print("product", l, m, "masks", selectors, "parity", assignments,
          "ordered pairs", len(backward))


def in_span(cols, t):
    basis = {}
    for z in cols:
        while z:
            i = z.bit_length()
            if i not in basis:
                basis[i] = z
                break
            z ^= basis[i]
    while t:
        i = t.bit_length()
        if i not in basis:
            return False
        t ^= basis[i]
    return True


def rectangle(d, q):
    # Test ST + J_d J_q (S intersect T) = central monomial, with both
    # masks subject to the mirror rule. Stride 2*d-1 prevents collisions
    # between distinct coefficients of the two-variable products.
    pos = [(2*d-1)*j+i for j in range(q) for i in range(d)]
    full_box = sum(1 << i for i in pos)
    mid = 1 << pos[-1]
    half = d*q//2
    passed = 0
    for s in mirrors(d*q):
        poly = sum(1 << pos[i] for i in bits(s))
        cols = [(poly ^ (full_box if s >> i & 1 else 0)) << j
                for i, j in enumerate(pos)]
        # Baseline T selects the first half, then each mirror pair can flip.
        rhs = mid
        for z in cols[:half]:
            rhs ^= z
        passed += in_span((cols[i] ^ cols[~i] for i in range(half)), rhs)
    print("rectangle", d, q, "first masks", 1 << half, "surviving", passed)
    if d > 1:
        assert passed == 0
    else:
        assert passed > 0


if __name__ == "__main__":
    for args in ((2, 2, 16), (2, 6, 0), (6, 2, 0), (2, 10, 256),
                 (10, 2, 256), (10, 10, 4096)):
        test_product(*args)
    for shape in ((1, 2), (1, 10), (1, 26), (3, 2), (5, 2), (7, 2),
                  (13, 2), (3, 6), (5, 6), (3, 10)):
        rectangle(*shape)
