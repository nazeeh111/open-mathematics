"""Check the exceptional signing family in the ordinary Laurent ring.

The eight lag combinations in progressions.py give the period in the
interior. This program certifies the endpoint reduction, the finite ranks
and both identities for the cleared, two-variable integer polynomials.
"""
if not __debug__:
    raise RuntimeError("verification requires Python assertions")

from collections import Counter
from progressions import masks, symbolic


def norm_identity(sign):
    # List entries are (coefficient, degree of z, degree of X).
    a = [(1,0,0),(-sign,0,1)]
    c = [(1,0,0),(1,4,0)]
    u, v = [], []

    def add(p, i, j, coeff, terms):
        p.extend((coeff*m, i+b, j+k) for m,b,k in terms)

    add(u,1,1,1,c)
    add(u,1,1,-1,a)
    add(u,5,3,1,a)
    add(u,2,1,1,a)
    add(u,6,3,1,a)
    add(v,0,0,1,a)
    add(v,4,2,-1,a)
    add(v,0,1,sign,c)
    add(v,1,1,-sign,c)
    add(v,1,2,1,c)
    add(v,3,0,1,a)
    add(v,3,2,-1,a)
    counts = Counter()
    for terms, scale in [(u,1), (v,1), (c,-2), (a,-8)]:
        for m,b,k in terms:
            for m2,b2,k2 in terms:
                counts[b-b2,k-k2] += scale*m*m2
    assert not any(counts.values())


def equation(n, u, v, d):
    raw = [(i, i+d) for w in (u, v) for i in w if i+d in w]
    assert len(raw) % 2 == 0
    value = len(raw)//2 % 2
    for i,j in raw:
        assert 0 <= i < j < n
        value ^= (2<<i) | (2<<j)
    return value


def shorten(q):
    # The representative has the same parity as q.
    p = 16 + q%2
    n, _, _, u, v = masks(q)
    m, _, _, s, t = masks(p)
    assert q >= p

    def phase(h):
        if h < 4:
            return h
        if q-h <= 2:
            return p-(q-h)
        return 4 + h%2

    def position(i):
        a, j = divmod(i, 4*q)
        h, r = divmod(j, 4)
        return 4*p*a + 4*phase(h) + r

    def small_position(i):
        a, j = divmod(i, 4*p)
        h, r = divmod(j, 4)
        return 4*p*a + 4*(h if h<4 or p-h<=2 else 4+h%2) + r

    assert {position(i) for i in u} == {small_position(i) for i in s}
    assert {position(i) for i in v} == {small_position(i) for i in t}
    for d in range(1, m):
        # Map each row of the smaller system to a row with the same
        # offsets at boundaries, or the same parity in the interior.
        a, j = divmod(d, 4*p)
        h, r = divmod(j, 4)
        large = 4*q*a + 4*(q-(p-h) if p-h <= 5 else h) + r
        expected = equation(m,s,t,d) ^ equation(m,s,t,d+4)
        got = equation(n,u,v,large) ^ equation(n,u,v,large+4)
        out = got & 1
        for i in u|v:
            if (got>>1) & (1<<i):
                out ^= 2 << position(i)
        # Apply the same interior parity identifications to the smaller row.
        rhs = expected & 1
        for i in s|t:
            if (expected>>1) & (1<<i):
                rhs ^= 2 << small_position(i)
        assert out == rhs


def exact(q):
    n, _, _, u, v = masks(q)
    basis = {}
    for d in range(1,n):
        row = equation(n,u,v,d)
        while row > 1:
            j = row.bit_length()-1
            if j in basis:
                row ^= basis[j]
            else:
                basis[j] = row
                break
        assert row != 1
    assert len(basis) == 8*q-1
    free = sorted(i+1 for i in u|v if i+1 not in basis)
    assert len(free) == 3
    results = set()
    for z in range(8):
        w = 1
        for j,i in enumerate(free):
            w |= (z>>j&1)<<i
        for i in sorted(basis):
            if (w & basis[i]).bit_count()%2:
                w |= 1<<i
        signs = w>>1
        results.add(signs)
        for d in range(1,n):
            total = sum((-1)**(((signs>>i)^(signs>>(i+d)))&1)
                        for group in (u,v) for i in group if i+d in group)
            expected = 8*(-1)**(d//4)*(q-d//4) if d%4==0 and d<4*q else 0
            assert total == expected
    assert len(results) == 8
    return len(basis)


if __name__ == "__main__":
    symbolic()
    for sign in (-1, 1):
        norm_identity(sign)
    print("Both cleared identities hold.")
    print("Ranks", [exact(q) for q in range(1,18)])
    for q in [18,19,20,21,28,35,47,72]:
        shorten(q)
    print("Endpoint substitutions passed.")
