"""Independent finite checks of the rotation paper. Run with python3 -B checks.py.

Uses integer coefficient matrices and exact rational arithmetic, no inputs or packages.
The short enumerations test the arguments. They do not replace the general proofs.
"""

from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import gcd, isqrt
from time import process_time

SIGNS = (-1, 1)
I = {0: (1, 0, 0, 1)}
J = {0: (0, -1, 1, 0)}
ZERO = (0, 0, 0, 0)


def rotation(t, d=1):
    return {0: (d, -t, t, d)}


def delay(j):
    assert j > 0
    return {0: (1, 0, 0, 0), j: (0, 0, 0, 1)}


def mul(left, right):
    out = {}
    for x, (a, b, c, d) in left.items():
        for y, (e, f, g, h) in right.items():
            s, t, u, v = out.get(x + y, ZERO)
            out[x + y] = (s+a*e+b*g, t+a*f+b*h, u+c*e+d*g, v+c*f+d*h)
    return {k: m for k, m in out.items() if m != ZERO}


def chain(*factors):
    out = I
    for factor in factors:
        out = mul(out, factor)
    return out


def divide(A, d):
    assert all(x % d == 0 for M in A.values() for x in M)
    return {k: tuple(x//d for x in M) for k, M in A.items()}


def transpose(A):
    return {k: (a, c, b, d) for k, (a, b, c, d) in A.items()}


def inner2(A, B):
    return sum(sum(x*y for x, y in zip(M, B[k])) for k, M in A.items() if k in B)


def mass(A):
    return sum(abs(x) for M in A.values() for x in M)//2


def column_norm(A, i):
    return sum(m[i]**2+m[i+2]**2 for m in A.values())


def nu(A):
    return min((x & -x).bit_length()-1 for m in A.values() for x in m if x)


def bits(A):
    # Bit i denotes the coefficient of z^i. No evaluation at roots of unity.
    return tuple(sum((M[i] & 1) << k for k, M in A.items()) for i in range(4))


def val(bits):
    assert bits
    return (bits & -bits).bit_length()-1


def primitive(A):
    return bits(divide(A, 1 << nu(A)))


def earliest(A):
    return min(val(f) for f in primitive(A) if f)


def bitmul(f, g):
    result = 0
    while g:
        result ^= f << val(g)
        g &= g - 1
    return result


def apply(A, x, y):
    a, b, c, d = A
    return bitmul(a, x) ^ bitmul(b, y), bitmul(c, x) ^ bitmul(d, y)


def check_seeds():
    seed = {3: -1, 4: Fraction(1, 2), 5: -1, 9: 1}
    for blocks in [(seed,), (seed, seed), (seed, seed, {1: 1})]:
        params = {}
        length = 1
        for block in blocks:
            n = max(block)+1
            params = {i*n: t for i, t in params.items()} | {(length-1)*n+i: t for i, t in block.items()}
            length *= n
        expected = [Fraction(params.get(i, 0)) for i in range(1, length)]
        M = I
        pos = 0
        for i, t in sorted(params.items()):
            M = chain(M, delay(i-pos), rotation(t))
            pos = i
        assert set(M) == set(range(length))
        assert all(abs(m[0])+abs(m[2]) == abs(m[1])+abs(m[3]) == 1 for m in M.values())
        C, E = ([Fraction(M[i][j]) for i in range(length)] for j in (0, 2))
        X, Y = ([c+s*e for c, e in zip(C, E)] for s in SIGNS)
        assert all(sum(x*y for row in (X, Y) for x, y in zip(row, row[d:])) == 0
                   for d in range(1, length))
        for t in expected:
            assert E[1] == t and C[-1] == E[0] == 0
            C, E = ([(x+t*y)/(1+t*t) for x, y in zip(C, E[1:])],
                    [(y-t*x)/(1+t*t) for x, y in zip(C, E[1:])])
        assert C == [1] and E == [0]
    print('Exact forward construction, all lags and inverse extraction at lengths 10, 100, 200')


@lru_cache(None)
def gap(g, cuts):
    prev = 0
    M = I
    for cut in cuts:
        M = chain(M, delay(cut-prev), J)
        prev = cut
    return mul(M, delay(g-prev))


def with_switches(gaps, hs, *switches):
    M = rotation(hs[0])
    for i, g in enumerate(gaps):
        cuts = tuple(cut for pos, cut in switches if pos == i)
        M = chain(M, gap(g, cuts), rotation(hs[i+1]))
    return M


def shortest_relation(gaps):
    for j in range(2, len(gaps)+1):
        for subset in combinations(gaps, j):
            if any(sum(x*s for x, s in zip(subset, signs)) == 0
                   for signs in product(SIGNS, repeat=j)):
                return j
    return None


def check_switches():
    total, single, double, ties, shared = 0, 0, 0, 0, 0
    examples = list(product(range(2, 7), repeat=3))
    examples.extend([(2, 4, 8, 16), (7, 8, 9, 10, 11), (2, 4, 8, 16, 32)])
    for gaps in examples:
        k = len(gaps)+1
        W = 1 << k
        j = shortest_relation(gaps)
        for hs in product(SIGNS, repeat=k):
            total += 1
            P = with_switches(gaps, hs)
            loss = W - mass(P)
            assert inner2(P, P) == 2*W
            if j:
                assert loss*(1 << j) >= W
            if loss*16 > W or hs[0] < 0 or hs[-1] < 0:
                continue
            assert j is None or j >= 4
            choices = [[(i, c) for c in sorted({1, g//2, g-1})] for i, g in enumerate(gaps)]
            singles = {}
            for group in choices:
                for pos in group:
                    i, a = pos
                    G = with_switches(gaps, hs, pos)
                    assert nu(G) == int(2*a == gaps[i])
                    singles[pos] = G, nu(G), earliest(G)
                    single += 1
            for left, right in combinations(choices, 2):
                for a, b in product(left, right):
                    G, g, oG = singles[a]
                    H, h, oH = singles[b]
                    K = with_switches(gaps, hs, a, b)
                    r = nu(K)
                    assert inner2(P, K) == -inner2(G, H)
                    assert (r >= 1) == bool(g or h)
                    assert r <= 2
                    if r == 2 or g == 0:
                        assert earliest(K) > oG
                    if r == 2 or h == 0:
                        assert earliest(K) > oH
                    if r == 2 and g and h:
                        assert b[0] != a[0]+1
                    if r == 2 and g != h:
                        assert b[0] == a[0]+1
                        assert any(x ^ y ^ z for x, y, z in zip(primitive(G), primitive(H), primitive(K)))
                        ties += 1
                    double += 1
            for i, d in enumerate(gaps):
                for a, b in combinations(range(1, d), 2):
                    K = with_switches(gaps, hs, (i, a), (i, b))
                    assert inner2(P, K) == 0
                    assert nu(K) == int(2*(b-a) == d)
                    shared += 1
    # Discard the three-gap condition. Distinct lengths alone allow a third collapse.
    gaps = (3, 2, 5, 4, 8)
    hs = (1, 1, 1, 1, -1, 1)
    K = with_switches(gaps, hs, (1, 1), (3, 2))
    assert nu(K) == 3 and 64 - mass(with_switches(gaps, hs)) >= 8
    # Explicit three-way ties. The first violates the gap condition, the next
    # two survive that condition and fail at the polynomial identity.
    for t, s, exchange in ((2, 1, False), (2, 1, True), (1, 1, True)):
        l, w = (t+s, t+2*s) if exchange else (t+s, t)
        gaps = (l+w, 2*t, s)
        hs = (1, 1, -1 if exchange else 1, 1)
        a, b = (0, l), (1, t)
        G, H, K = [with_switches(gaps, hs, *cuts) for cuts in ((a,), (b,), (a, b))]
        assert (nu(G), nu(H), nu(K)) == (0, 1, 2)
        assert earliest(G) == earliest(H) < earliest(K)
        assert (shortest_relation(gaps) is None) == exchange
        if exchange:
            defect = (1 << (l+2*s)) ^ (1 << (l+2*t))
            assert all(x ^ y == defect for x, y in zip(primitive(G), primitive(H)))
            assert (not defect) or val(defect) < earliest(K)
    assert ties > 0
    print(f'Switch tests: {total} base chains, {single} singles, {double} distinct-gap doubles, '
          f'{ties} potential three-way ties, {shared} shared-gap doubles')
    print('Distinct-gap negative control (3,2,5,4,8): valuation 3 when 3+5=8 is allowed')


def vp(n, p):
    assert n
    i = 0
    while n % p == 0:
        n //= p
        i += 1
    return i


def gm(z, w):
    a, b = z
    c, d = w
    return a*c-b*d, a*d+b*c


def powers(base, cutoff):
    x = 1
    while x <= cutoff:
        yield x
        x *= base


def check_budget():
    # Compute Gaussian powers with ordinary integer pairs.
    for base, p, period in ((4, 5, 1), (2, 17, 4)):
        sq = gm((base, 1), (base, 1))
        fourth = gm(sq, sq)
        cur = (1, 0)
        for r in range(1, 1201):
            cur = gm(cur, fourth)
            value = vp(2*cur[1], p)
            assert value == (0 if r % period else 1+vp(r//period, p))
    # Cover every supported norm numerator through 2^40. For each, enumerate
    # exactly the denominators coprime to it from the permitted prime support.
    limit = 1 << 40
    reps, dyadic = [], {}
    for e in (1, 2):
        for a in powers(5, limit//e):
            for b in powers(17, limit//(e*a)):
                N = e*a*b
                bound = isqrt(N-1)
                for f in powers(5 if a == 1 else bound+1, bound):
                    for g in powers(17 if b == 1 else bound+1, bound//f):
                        for h in powers(2 if e == 1 else bound+1, bound//(f*g)):
                            d = f*g*h
                            u = isqrt(N-d*d)
                            if u*u+d*d != N or gcd(u, d) != 1:
                                continue
                            v = Fraction(u, d)
                            if f*g == 1:
                                dyadic.setdefault(a*b, set()).add(v)
                                continue
                            w = vp(N, 5)+2*vp(N, 17)-2*vp(d, 5)-4*vp(d, 17)
                            assert w >= 0 and w % 2 == 0
                            reps.append((w, v))
    assert {v for w, v in reps if w == 0} == {Fraction(3, 5), Fraction(31, 17)}
    half, quarter, threeq = Fraction(1, 2), Fraction(1, 4), Fraction(3, 4)
    assert dyadic[5] == {half, 2, 3}
    assert dyadic[17] == {quarter, 4}
    assert dyadic[25] == {threeq, 7}
    survivors = set()
    rows = set()
    for factors in ((5, 17), (5, 25), (5, 5, 5)):
        for vals in product(*(dyadic[n] for n in factors)):
            if vals[0] >= 1 or vals[-1] >= 1:
                continue
            for x, y in product(range(26), range(13)):
                params = vals+(Fraction(3, 5),)*x+(Fraction(31, 17),)*y
                scale = Fraction(1)
                for t in params:
                    scale *= 1+t*t
                k_a = vp(scale.denominator, 2)-vp(scale.numerator, 2)
                if scale*Fraction(2)**k_a != 85:
                    continue
                s_a = k_a + len(params)
                h = sum(t.numerator % 3 == 0 for t in params)
                rows.add((vals, x-2*y, k_a+3*y, s_a))
                if Fraction(2)**(s_a-h) >= 85:
                    survivors.add((vals, x, y))
    assert rows == {((half, quarter), 0, 6, 8), ((half, threeq), 1, 5, 8),
                    ((half, half, half), 1, 5, 9), ((half, 2, half), 1, 3, 7),
                    ((half, 3, half), 1, 2, 6)}
    assert survivors == {((half, quarter), 0, 0), ((half, half, half), 1, 0)}
    print(f'Gaussian valuations: 2 x 1200 fourth powers. Supported norms through 2^40: '
          f'{len(reps)} nondyadic representations. All 5 budget rows checked through y=12')


def check_reflection():
    # The denominator-five core is DJ up to an irrelevant scalar modulo five.
    words = [w for i in range(4) for w in product((-1, 0, 1), repeat=i)]
    def stage(t, d=1):
        return mul(delay(1), rotation(t, d))
    ordinary = {w: chain(*(stage(t) for t in w)) for w in words}
    right = {(s, w): mul(ordinary[w], stage(s, 2)) for s in SIGNS for w in words}
    total = matches = 0
    for (s, w) in right:
        L = chain(stage(s, 2), ordinary[w], delay(1), J)
        for (t, v), R in right.items():
            ok = all(a % 5 == 0 for m in mul(L, R).values() for a in m)
            assert ok == (s == -t and v == tuple(-u for u in reversed(w)))
            total += 1
            matches += ok
    print(f'Mod-five reflection: {matches} vanishing products out of {total} tested')


def Q(l, s, eps):
    return divide(chain(rotation(s, 2), delay(l), rotation(3*eps, 5), delay(l), rotation(-s, 2)), 5)


def bs(j, swap):
    f = 1 ^ (1 << (2*j))
    g = f ^ (1 << j)
    return (f, g, g, f) if swap else (g, f, f, g)


def ls(l, swap):
    a, b, c, d = bs(l, swap)
    return a << l, b, c << l, d


def check_inner():
    delays = range(1, 5)
    B, L = {}, {}
    for j in delays:
        for a, b, d in product(SIGNS, repeat=3):
            left = chain(rotation(a), delay(j), rotation(d, 2))
            for k in delays:
                full = chain(left, delay(k), rotation(b))
                assert (nu(full) >= 1) == (k == j)
                if j == k:
                    half = divide(full, 2)
                    assert bits(half) == bs(j, a != b)
                    B[j, a, b, d] = half
        for a, s, ep in product(SIGNS, repeat=3):
            q = Q(j, s, ep)
            assert column_norm(q, 0) == column_norm(q, 1) == 34
            for k in delays:
                full = chain(rotation(a), delay(k), q)
                assert (nu(full) >= 1) == (k == j)
                if j == k:
                    half = divide(full, 2)
                    assert bits(half) == ls(j, a*ep < 0)
                    L[j, a, s, ep] = half
    # For any integers u,v,w > 0 the outer condition is x + z^u y = 0.
    count = even = 0
    for (j, *_), bmat in B.items():
        bitsB = bits(bmat)
        for u, w, l in product(delays, repeat=3):
            x, y = apply(bitsB, 1 << l, 1 << w)
            assert x != y << u  # Inner B with Q as the right endpoint.
            x, y = apply(bitsB, 1, 1 << w)
            assert x != y << u  # Inner B alone.
        for (l, *_), lmat in L.items():
            for trans in (False, True):
                R = transpose(lmat) if trans else lmat
                bitsR = bits(R)
                for w in delays:
                    x, y = apply(bitsR, 1, 1 << w)
                    for v in delays:
                        g, h = apply(bitsB, x, y << v)
                        for u in delays:
                            count += 1
                            if g != h << u:
                                continue
                            assert trans and j == l == v and u == w
                            even += 1
                            # The outer signs do not affect parity. Check actual
                            # half-product, both norms and the occupancy bound.
                            for a, b in product(SIGNS, repeat=2):
                                out = divide(chain(rotation(a), delay(u), bmat, delay(v),
                                                   R, delay(w), rotation(b)), 2)
                                assert len(out) <= 28
                                assert both_large(out)
    assert even > 0
    print(f'Disjoint intervals: {count} parity tests, {even} even. '
          f'All {4*even} resulting integral outer intervals exceed the binary bound')
    for (l, *_), lmat in L.items():
        R = bits(lmat)
        for u, v, w in product(delays, repeat=3):
            x, y = apply(R, 1, 1 << w)
            assert x != (y << u)
            assert ((x << u) == (y << v)) == (u == v and w == l)
            x, y = apply(R, 1 << w, 1 << v)
            assert x != (y << u)


def both_large(M):
    return all(column_norm(M, j) == 85 and
               max(abs(m[i]) for m in M.values() for i in (j, j+2)) > 1
               for j in range(2))


def check_nested():
    count = passed = halfcount = 0
    for l, j in product(range(1, 5), repeat=2):
        for a, delta, s, eps in product(SIGNS, repeat=4):
            fixed = chain(rotation(a), delay(j), rotation(delta, 2))
            q = Q(l, s, eps)
            for b in range(1, 9):
                full = chain(fixed, delay(b), q)
                assert (nu(full) >= 1) == (b == j+l)
                if b == j+l:
                    U = divide(full, 2)
            # Independent evaluation of the displayed two summands for U.
            qrep = ls(l, a*eps > 0)
            f = (1 << l) ^ (1 << (l+2*j))
            expected = tuple((x << j) ^ g for x, g in zip(qrep, (f << l, f, f << l, f)))
            actual = bits(U)
            assert actual == expected
            if j == l:
                assert tuple(map(abs, U[0])) == (4, 2, 4, 2)
                assert abs(U[l][0]) == 2
            for r in range(1, 9):
                x, y = apply(actual, 1, 1 << r)
                for p in range(1, 9):
                    count += 1
                    ok = (x == y << p)
                    assert ok == (j == l and (r == p+l if a*eps > 0 else p+r == l))
                    if not ok:
                        continue
                    passed += 1
                    assert r != l
                    M = chain(delay(p), U, delay(r))
                    first = min(k for k, m in M.items() if any(i % 4 for i in m))
                    assert first == min(r, l)
                    assert sorted(i % 4 for i in M[first]) == [0, 0, 0, 2]
                    for h, g in product(SIGNS, repeat=2):
                        halfcount += 1
                        V = divide(chain(rotation(h), M, rotation(g)), 2)
                        assert [val(x) for x in bits(V)] == [first]*4
                        for u, w in product(range(1, 5), repeat=2):
                            x2, y2 = apply(bits(V), 1, 1 << w)
                            assert x2 != y2 << u
    assert passed > 0
    print(f'Nested intervals with A,Q initially together: {count} second parity tests, '
          f'{passed} even, {halfcount} signed V matrices. No third replacement')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Please enable assertions')
    start = process_time()
    for case in (check_seeds, check_switches, check_budget, check_reflection, check_inner, check_nested):
        case()
    print(f'CPU seconds: {process_time()-start:.3f}')
