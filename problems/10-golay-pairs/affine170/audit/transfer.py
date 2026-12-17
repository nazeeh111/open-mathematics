#!/usr/bin/env python3
"""Check the symbolic long-window reduction and compare the tiny systems
with direct sign rows under ordinary, unwrapped autocorrelation.
"""
from collections import defaultdict
from functools import cache
from pathlib import Path


def reverse(x, n):
    return int(f"{x:0{n}b}"[::-1], 2)


def multiply(x, y):
    product = 0
    while y:
        product ^= x << ((y & -y).bit_length() - 1)
        y &= y - 1
    return product


def direct_problem(n):
    """Exhaust all pairs up to independent sign choices, using aperiodic lags."""
    m = n // 2
    H = (1 << m) - 1
    J = (1 << n) - 1
    alternating = sum(1 << i for i in range(1, n, 2))

    def lags(x):
        coeffs = []
        for j in range(1, n):
            diff = (x ^ (x >> j)) & ((1 << (n-j)) - 1)
            coeffs.append(n - j - 2 * diff.bit_count())
        return tuple(coeffs)

    def disagreement(x):
        f = (x ^ (x >> m)) & H
        return f ^ reverse(f, m)  # uncentered representation

    def sets(x, y):
        return J ^ x ^ y, J ^ x ^ reverse(y, n)

    def verify(x, y):
        s, t = sets(x, y)
        assert (s ^ reverse(s, n)) == (t ^ reverse(t, n)) == J
        assert multiply(s, t) == multiply(J, s & t) ^ (1 << (n-1))
        assert disagreement(x) == disagreement(y) != 0
        assert disagreement(x) == ((s ^ t ^ ((s ^ t) >> m)) & H)

    catalog = defaultdict(list)
    for i in range(0, 1 << n, 2):
        catalog[lags(i)].append(i)
    observed, pairs, normalized = {}, 0, set()
    for a, xs in list(catalog.items()):
        for x in xs:
            for y in catalog.get(tuple(-v for v in a), ()):
                pairs += 1
                for u in (x, x ^ J):
                    for v in (y, y ^ J):
                        verify(u, v)
                        xx, yy = u, v
                        if (xx ^ yy) & 1:
                            yy ^= J
                        if (xx ^ (yy >> (n-1))) & 1:
                            xx ^= alternating
                            yy ^= alternating
                        assert all(l+r==0 for l, r in zip(lags(xx), lags(yy)))
                        assert disagreement(xx) == disagreement(x)
                        verify(xx, yy)
                        s, t = sets(xx, yy)
                        assert s & t & 1
                        c = m//2
                        B = (s ^ t) ^ (1 << c) ^ (1 << (m+c))
                        assert B == reverse(B, n) and not (B & 1)
                        code = (B & H) >> 1
                        normalized.add((xx, yy))
                        observed[code] = min(observed.get(code, (J, J)), (xx, yy))
                        # A union substituted for intersection fails here.
                        assert multiply(s,t) != multiply(J,s | t) ^ (1 << (n-1))
    signs = lambda z: "".join("-" if (z >> i) & 1 else "+" for i in range(n))
    print(f"n={n} pairs fixing both first signs positive={pairs}, "
          f"distinct normalized ordered pairs={len(normalized)}")
    for code, (xx, yy) in sorted(observed.items()):
        print(f"  B code {code} X={signs(xx)} Y={signs(yy)}")
    return set(observed)


def all_assignments(q, h):
    """Every mirror assignment, a literal ordinary polynomial product per B."""
    m = q*h
    c = m//2
    n = 2*m
    J = (1 << n)-1
    H = (1 << m)-1
    selectors = []
    for w in range(1 << (q//2)):
        width_q = w | reverse(w, q)
        D = multiply(width_q, H // ((1 << q)-1)) ^ (1 << c)
        for x in range(1 << c):
            lower = (x << 1) | 1
            bottom = lower | (
                reverse(lower ^ D ^ H, m) & ~((1 << (c+1))-1)
            )
            s = bottom | ((bottom ^ D) << m)
            assert s ^ reverse(s, n) == J
            selectors.append(s)
    assert len(set(selectors)) == 1 << (q//2+c)
    for code in range(1 << (q-1)):
        B = (code << 1) | reverse(code << 1, 2*q)
        A = multiply(B, J // ((1 << (2*q))-1)) ^ ((1 << c) | (1 << (c+m)))
        first = 0
        consistent = 0
        for s in selectors:
            t = s ^ A
            raw = multiply(s, t) ^ multiply(J, s & t) ^ (1 << (n-1))
            defect = (raw ^ (raw << (2*q))) & J
            if defect:
                first = max(first, (defect & -defect).bit_length())
            else:
                consistent += 1
        yield code, 0 if consistent else first


def overlap(q, source_h, target_h):
    """Encode complete symbolic equations in the source variables.

    Source h may be small. Target h is the same length or a representative.
    For each equation, slot zero is its affine part in selector variables
    (including w), and slot j is its coefficient of B_j. Multiplication by
    a bitmask for A shifts these coefficient slots without carries.
    """
    m, c = target_h*q, target_h*q//2
    sc = source_h*q//2
    L = 2*q
    stride = sc+1+q//2

    @cache
    def s(i):
        if i < 0 or i >= 2*m:
            return 0
        if i >= m:
            return 1 ^ s(2*m-1-i)  # complement by mirror
        if i > c:
            j = m-1-i
            r = min(j % q, q-1-(j % q))
            d = 0 if r == q//2 else 1 << (1+sc+r)
            return 1 ^ s(j) ^ d
        if i <= 6*q:
            return 1 << i  # i=0 means the constant 1
        assert c-i <= 6*q, (q, source_h, target_h, i, c, "outside copied ranges")
        return 1 << (sc-(c-i))

    @cache
    def a(i):
        b = min(i % L, L-1-(i % L))
        return (1 if i in (c,c+m) else 0) ^ ((1 << (b*stride)) if b else 0)

    def equation(i):
        assert 0 <= i < 2*m-1
        value = 0
        if i%2 == 0:
            value ^= s(i//2) ^ s((i-L)//2)
        # Difference of S*A at i and i-L. For the overlapping indices,
        # the periodic term cancels and only the four impulses remain.
        for r in (c, c+m, c+L, c+m+L):
            if L <= r <= i:
                value ^= s(i-r)
        for j in range(max(0,i-L+1), i+1):
            value ^= s(j) * (a(i-j) ^ a(j) ^ 1)
        return value

    return [equation(i) for u in (0,c,m)
            for i in range(max(0, u-4*q), u+4*q+1)
            if u != c or i%2]


def check_overlap():
    total = groups = 0
    for q in range(3, 26, 2):
        for h in range(13, 28, 2):
            representative = 61 if h%4==1 else 63
            original = overlap(q, h, h)
            copied = overlap(q, h, representative)
            assert original == copied, (q,h)
            assert len(original) == 16*q+2+((q*h//2)%2)
            total += len(original)
            groups += 1
        # Opposite h mod 4 changes the number of odd middle coefficients.
        assert len(overlap(q,13,61)) != len(overlap(q,13,63))
    print(f"All {total} symbolic equations matched in {groups} transferred groups. "
          "Switching the representative changed the odd-index count in every q.")


def check_trials():
    table = {}
    for line in (Path(__file__).resolve().parents[1]/'records'/'trial.txt').read_text().splitlines():
        if line.startswith("trial "):
            q,h,code,keep,pos = map(int, line.split()[1:])
            key = q,h,code
            assert key not in table
            table[key] = keep,pos
    observed = {}
    for q in (3,5):
        for h in (1,3):
            observed[q,h] = set()
            for code, pos in all_assignments(q,h):
                keep, result = table.pop((q,h,code))
                assert pos == result, (q,h,code,pos,result)
                if pos == 0:
                    assert keep
                    observed[q,h].add(code)
    assert not table
    assert direct_problem(6) == observed[3,1] == set()
    assert direct_problem(10) == observed[5,1] == {9,14}
    assert observed[3,3] == observed[5,3] == set()
    print("40/40 tiny systems agree by exhaustive assignment, including every B=0.")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Use Python with assertions enabled")
    check_trials()
    check_overlap()
