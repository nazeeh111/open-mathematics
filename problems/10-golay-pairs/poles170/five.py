"""Join five nondyadic parameters at the central one. Run from this folder."""
from fractions import Fraction
from functools import lru_cache
from math import gcd, isqrt
from magnitudes import M, divisors, dyadics, inverse_norm, odd, report


@lru_cache(maxsize=6000)
def candidates(B, limit):
    """Triples (positive numerator, denominator, odd norm part)."""
    out = []
    d = B
    while d*d < 2*limit:
        for u in range(1, isqrt(2*limit-d*d)+1):
            if gcd(u, d) == 1:
                Q = odd(u*u+d*d)
                if Q <= limit:
                    out.append((u, d, Q))
        d *= 2
    return out


def five(left, right):
    v, A, B, s = left
    w, D, C, t = right
    a, b = v//B, w//C
    n = M*A*D*B*C
    # Odd norm parts of the interior three rotations are Q, S, R.
    # U, V are the costs of the intervening dyadic lists.
    # a Q U = E g, b R V = E f, g f S = n.
    cap = 4*M*A*D*B*B//(v*w)
    for u, d, Q in candidates(B, cap):
        for U, before in dyadics(cap//Q):
            L = a*Q*U
            for g in divisors(gcd(n, L)):
                E = L//g
                h = n//g
                if E == 1 or E*E >= 2*h:
                    continue
                rest, rem = divmod(h*E, b)
                if rem or 4*rest <= E*E*C*C:
                    continue
                # S divides h and rest and is coprime to E.
                y = gcd(h, rest)
                while (factor := gcd(y, E)) > 1:
                    y //= factor
                if 2*y <= E*E:
                    continue
                for S in divisors(y):
                    if 2*S <= E*E or S*C*C >= 2*rest:
                        continue
                    for central in inverse_norm(E, S):
                        RV = rest//S
                        for V, after in dyadics(2*RV//(C*C)):
                            if RV % V:
                                continue
                            for x in inverse_norm(C, RV//V):
                                yield (*s, Fraction(u, d), *before,
                                       central, *after, x, *t[::-1])


if __name__ == "__main__":
    report(5, five)
