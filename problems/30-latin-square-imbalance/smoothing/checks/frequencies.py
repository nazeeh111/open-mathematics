"""Finite tests for the two cosine frequencies and the primitive-index sum.

Use a small divisor-closed set for testing the algebra. It does not
stand in for the large parameter estimates of the prime sum lemmas.
"""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations
from math import gcd, sin, cos
from response import K, ratios, theta, twopi, variation


def mobius(n):
    ans = 1
    for q in range(2, n+1):
        if n % q == 0:
            ans *= -1
            n //= q
            if n % q == 0:
                return 0
    return ans


def parity_test():
    count = 0
    for M in [1, 3, 12, 26]:
        for j in range(1, M+1):
            for b in range(1, 1+M//j):
                for d in range(1, M+1):
                    s = b*j
                    lhs = (s-d) % 2 == 0 and gcd((s+d)//2, (s-d)//2) == 1
                    rhs = 0
                    for h in range(1, M+1):
                        if b % (h//gcd(h, j)) or d % h:
                            continue
                        if (s//h-d//h) % 2 == 0:
                            rhs += mobius(h)
                    assert lhs == rhs, (s, d, j, lhs, rhs)
                    count += 1
    return count


def coefficients(M, S, values):
    codes = [(u, v) for u, v in ratios(M) if u+abs(v) <= M]
    assert set(values) <= set(codes)
    assert all(z in S for r in S for z in range(1, r+1) if r % z == 0)
    Z = float(sum(Fraction(1, r) for r in S))
    coeffs = defaultdict(float)
    amplitudes = {}
    for u, v in codes:
        d, s = u-v, u+v
        h = K(u, v) - u*v*values.get((u, v), 0)/2
        amplitudes[s, d] = h/d
        for r in S:
            coeffs[s*r] += twopi*h/(Z*d)*sin(twopi*r*d*theta)
    return dict(coeffs), amplitudes, Z


def split(j, M):
    t = j
    for i in range(2, M+1):
        while t % i == 0:
            t //= i
    return j//t, t


def test():
    M = 9
    primes = [11, 13, 17, 19, 23, 29]
    S = [1] + primes + [x*y for x, y in combinations(primes, 2) if x*y < 230]
    values = {(2, -1): .13, (4, 3): -.17}
    F, A, Z = coefficients(M, S, values)
    extras = [(s*t+1, s*t-1) for s, d in A for t in S if s*t > 2]
    tests = set(ratios(36)) | {(u//gcd(u, v), v//gcd(u, v)) for u, v in extras}
    seen = set()
    worst = 0.
    for u, v in sorted(tests):
        s, d = u+v, u-v
        control = total = 0.
        for j, sign in [(s, 1), (d, -1)]:
            j0, t = split(j, M)
            if t not in S or j0 > M:
                continue
            for (s0, d0), h in A.items():
                if s0 % j0:
                    continue
                b = s0//j0
                diff, add = t*d0-b*d, t*d0+b*d
                assert add > 0
                assert (diff == 0) == (j == s and s == s0 and d == d0)
                factor = -sign*2*d*h/(u*v*b*Z)
                if diff == 0:
                    assert j0 == s and t == 1
                    control += factor*Z
                    seen.add((s, d))
                for r in S:
                    if r % t:
                        continue
                    a = r//t
                    total += factor*(cos(twopi*theta*a*diff) -
                                     cos(twopi*theta*a*add))/a
        worst = max(worst, abs(total-variation(u, v, F)))
        if max(s, d) <= M:
            assert abs(control+2*K(u, v)/(u*v)-values.get((u, v), 0)) < 1e-12
        else:
            assert control == 0
    assert worst < 2e-10 and seen == set(A)
    print("Cosine decomposition", len(tests), "ratios,", len(seen),
          "resonances, discrepancy", worst, "parity tests", parity_test())


if __name__ == "__main__":
    test()
