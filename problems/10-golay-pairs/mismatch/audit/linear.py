"""Direct Boolean linear systems and exhaustive short sign checks."""

import itertools
import math
from collections import Counter, defaultdict

if not __debug__:
    raise RuntimeError('Assertions must be enabled')


def mask(width):
    return (1 << width) - 1


def reverse(bits, top):
    return int(format(bits, f"0{top+1}b")[::-1], 2)


def index(bits):
    assert bits
    return (bits & -bits).bit_length() - 1


def bits(row):
    return sum((v != 0) << j for j, v in enumerate(row))


def run(bits):
    return index(bits + 1)


def polynomial_gcd(x, y):
    while y:
        if x < y:
            x, y = y, x
        x ^= y << (x.bit_length() - y.bit_length())
    return x


def linear_solution(p, d):
    """Solve all lag equations directly by binary Gaussian elimination.

    The unknowns are Q_0,...,Q_(d-1), with Q_d=0.  Let R=P+Q.
    At lag k the Q-Q terms cancel, leaving linear Q-P and P-Q
    terms plus a known P-P term. Bit d is the augmented column.
    """
    if not p.bit_count() % 2:
        return None
    system = [0] * d
    unknowns = mask(d)
    for k in range(d, 0, -1):
        row = ((p >> k) ^ (p << k)) & unknowns
        row |= ((p & (p >> k)).bit_count() & 1) << d
        while row & unknowns:
            j = index(row)
            if not system[j]:
                system[j] = row
                break
            row ^= system[j]
        else:
            if row:
                return None
    assert all(system), (p, d, "consistent nonunique system")
    q = 1 << d
    for j in range(d-1, -1, -1):
        q |= ((system[j] & q).bit_count() & 1) << j
    q &= unknowns
    r = p ^ q
    assert q & 1 and not r & 1 and q.bit_length() + index(r) == d + 1
    assert not any(((q & (q >> k)).bit_count() + (r & (r >> k)).bit_count()) & 1
                   for k in range(1, d+1))
    return q, r


def general_inputs():
    count = units = 0
    for d in range(1, 13):
        for interior in range(1 << (d-1)):
            p = 1 | (interior << 1) | (1 << d)
            sol = linear_solution(p, d)
            assert (sol is not None) == (polynomial_gcd(p, reverse(p, d)) == 1)
            count += 1
            units += sol is not None
    print("General sums through d=12", count, "solutions", units, flush=True)


def check_arcs(d, i, q, r, groups):
    assert 0 < i < d-i and math.gcd(d, i) == 1
    period = d-2*i
    a, rho = divmod(period, 3)
    assert rho in (1, 2)
    inverse = pow(i, -1, period)
    H = [int((j*inverse % period) % 3 != (-rho) % 3) for j in range(period)]
    assert sum(H) == 2*a+1
    kappa = a+3-rho
    assert kappa == 2*sum(H) + 1 - period
    def word(j):
        return H[j % period]
    for j in range(period):
        assert word(j) == word(-j)
        assert word(j-i) or word(j)
        assert word(j-i) ^ word(j) ^ word(j+i) == (j == 0)
    for j in range(1, d+1):
        if j <= i:
            assert (r >> j) & 1 == word(j)
        if j >= i:
            assert (r >> j) & 1 == word(d-j)
    h = index(r)
    L = d-h
    m = q.bit_count() + r.bit_count()
    F = sum(word(j) for j in range(1, i))
    E = 2*F-i+1
    assert E >= 0 and m == 4*F + 2*sum(H) + 3
    assert m-L == 2*E+h+kappa and m % 4 == 1
    assert h == next(j for j in (1, 2) if word(j))
    left_q, right_q = run(q), run(reverse(q, L))
    left_r, right_r = run(r >> h), run(reverse(r, d))
    if period == 1:
        groups["period1"] += 1
        assert left_r == right_r == L+1 == m-L and left_q == right_q == i
        if i > 1:
            assert not (q >> i) & 1
            assert left_r + i == 3*i+1 < 4*i == 2*m-1-L-left_r
        return
    w = next(j for j in range(1, period+1) if not word(j+h))
    assert w <= (a if h == 1 else kappa)
    if h == 2 and w > a:
        assert period in (2, 5, 7)
        groups[f"overlap-period-{period}"] += 1
    if period == 2 and i == 1:
        assert m == 5
        groups["tiny"] += 1
        return
    assert h+w < i+period
    assert right_r == (w+1 if h == 1 else 1)
    assert right_q == w
    assert max(right_q, right_r, left_r) < m-L
    if i >= h+w:
        assert left_r == w
        groups["R-left-simple"] += 1
    elif i < h:
        assert i == 1 and h == 2 and left_r == 1
        groups["R-left-short"] += 1
    elif h == 1:
        assert rho == 1 and left_r <= 2*i+w < m-L
        assert not (r >> (2*i+w+1)) & 1
        groups["R-left-cross-1"] += 1
    else:
        assert rho == 1 and left_r <= 2*i-3 < m-L
        assert not (r >> (2*i-1)) & 1
        groups["R-left-cross-2"] += 1
    if left_q >= m-L:
        assert h == 1 and i == w+1 == a+1 and i >= 2
        assert d == 5*i-1 and L == 5*i-2 and m == 8*i-3
        assert q == mask(3*i) | (mask(i-1) << (4*i))
        assert left_q == 3*i and 2*m-1-L-left_q == 8*i-5
        for other, hole in [(r >> h, 4*i-1), (reverse(r, d), 5*i-1)]:
            assert not ((q | (other << left_q)) >> hole) & 1
            assert hole < 8*i-5
        groups["Q-left-exception"] += 1
    else:
        groups["Q-left-short"] += 1


def check_placements(q, r, d, i, placements):
    m = q.bit_count() + r.bit_count()
    h, N = index(r), 2*m-1
    L = d-h
    assert q.bit_length()-1 == L and abs(q.bit_count()-r.bit_count()) == 1
    assert m % 4 == 1
    c = math.gcd(d, i)
    if c >= 4:
        assert N-L <= 1
    for a, b in [(q, r >> h), (r >> h, q)]:
        for x, y in itertools.product({a, reverse(a,L)}, {b, reverse(b,L)}):
            ar, br = reverse(x, L), reverse(y, L)
            for s in range(1, N-L):
                t = N-L-s
                terms = [x, y << s, br << t, ar << (s+t)]
                if any(u & v for u,v in itertools.combinations(terms, 2)):
                    continue
                assert sum(terms) == mask(N+1)
                assert run(x) == min(s,t) and max(s,t) < m
                assert c in (1,3) and m == 5
                placements[(d,i,min(s,t),max(s,t))] += 1


def trinomials(limit):
    groups, placements = Counter(), Counter()
    count = units = 0
    for d in range(2,limit+1):
        for i in range(1, d):
            p = 1 | (1 << i) | (1 << d)
            sol = linear_solution(p, d)
            c = math.gcd(d, i)
            permitted = ((d-2*i)//c) % 3 != 0
            assert (sol is not None) == permitted
            count += 1
            if sol is None:
                continue
            units += 1
            q, r = sol
            if 2*i > d:
                assert (reverse(r, d), reverse(q, d)) == linear_solution(reverse(p,d), d)
                continue
            if c > 1:
                reduced_q, reduced_r = linear_solution(1 | (1 << (i//c)) | (1 << (d//c)), d//c)
                for z, small in [(q,reduced_q),(r,reduced_r)]:
                    assert z == sum(((small >> j) & 1) << (c*j) for j in range(d//c+1))
                groups["dilated"] += 1
            else:
                check_arcs(d, i, q, r, groups)
            check_placements(q, r, d, i, placements)
    assert set(placements) == {(3,1,3,4),(4,1,3,4),(9,3,1,2),(12,3,1,2)}
    print("All trinomials through", limit, count, "solutions", units, flush=True)
    print("Up to reflection, overlapping branch totals", dict(groups), flush=True)
    print("Cover counts by d, i, min(s,t), max(s,t)", dict(placements), flush=True)


def signed_norm(a,b):
    return all(sum(x*y for row in (a,b) for x,y in zip(row, row[k:])) == 0
               for k in range(1,len(a)))


def test_binary(u,v,n):
    x,y = [[1-2*((z>>j)&1) for j in range(n)] for z in (u,v)]
    assert signed_norm(x,y)
    C = [(r+s)//2 for r,s in zip(x,y)]
    E = [(r-s)//2 for r,s in zip(x,y)]
    a = [(r-s)//2 for r,s in zip(C,E[::-1])]
    b = [(r+s)//2 for r,s in zip(E,C[::-1])]
    assert C == [r+s for r,s in zip(a,b[::-1])]
    assert E == [r-s for r,s in zip(b,a[::-1])]
    assert signed_norm(a,b)
    occupied = bits(a) | bits(b)
    assert not bits(a) & bits(b) and occupied ^ reverse(occupied,n-1) == mask(n)
    needs_flip = not (occupied & 1)
    if needs_flip:
        a, b = a[::-1], b[::-1]
    if not a[0]:
        a, b = b, a
    assert a[0] and not a[-1] and not b[0] and not b[-1]
    L = bits(a).bit_length()-1
    A = bits(a)
    B = bits(b) >> index(bits(b))
    assert B.bit_length() == L+1
    m = n//2
    found = set()
    for p,q in itertools.product({A,reverse(A,L)},{B,reverse(B,L)}):
        for h in range(-L-1,L+2):
            D = ((p << max(0,-h)) ^ (q << max(0,h))).bit_count()
            assert D % 2 == m % 2
            if D == 1:
                assert not h and m == 5
            if D == 3 and h:
                assert n == 10
            if D <= 2 and D % 2 == 0:
                assert p == (q if D == 0 else reverse(q,L))
            if D <= 3:
                found.add((D,bool(h)))
    if any(z[0] in (0,2) for z in found):
        if A != B:
            b = b[::-1]
        s = index(bits(b))
        assert bits(b) == A << s
        C = [r+s for r,s in zip(a,b[::-1])]
        E = [r-s for r,s in zip(b,a[::-1])]
        assert n % (2*s) == 0
        assert all(bool(C[j]) == (j//s % 2 == 0) for j in range(n))
        assert all(bool(E[j]) == (j//s % 2 == 1) for j in range(n))
        assert signed_norm([v for v in C if v], [v for v in E if v])
    return needs_flip, found


def signed_cases():
    for n in range(4,17,2):
        data = defaultdict(list)
        for u in range(1 << n):
            ac = tuple(n-k-2*((u ^ (u >> k)) & mask(n-k)).bit_count() for k in range(1,n))
            data[ac].append(u)
        pairs = flips = 0
        distances = Counter()
        witness = None
        for vec,rows in data.items():
            for u,v in itertools.product(rows,data.get(tuple(-x for x in vec),())):
                flip, seen = test_binary(u,v,n)
                pairs += 1
                flips += int(flip)
                if flip and witness is None:
                    witness = (u,v)
                distances.update(seen)
        assert pairs == {4:32,6:0,8:192,10:128,12:0,14:0,16:1536}[n] == 2*flips
        print("Signed length",n,"ordered pairs",pairs,"N occupied",flips,
              "first mask example",witness,"small D, h!=0",dict(distances), flush=True)


if __name__ == "__main__":
    general_inputs()
    trinomials(96)
    signed_cases()
    print("PASS")
