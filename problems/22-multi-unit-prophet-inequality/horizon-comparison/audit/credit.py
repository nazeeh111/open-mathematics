"""Reproduce the endpoint prices for the clock table with integer and rational arithmetic."""
from fractions import Fraction as Fr
from math import comb, isqrt

S = 10**6
R = 65
MU = Fr(31680315457678, 2251799813685248)
COST = (50643496448130551799808 + Fr(14143310853144437723938816, 21800)) / (
    2 * 8998912 * 2251799813685248
)


def certified(k, p, credit, rate=Fr(1, 400), multiplier=1):
    lo = isqrt(S*S*k*p // (k+p))
    x, y = Fr(lo, S), Fr(lo+1, S)
    assert x*x*(k+p) <= k*p <= y*y*(k+p)
    # The coefficients are those of Moment.target. Bound the terms
    # of each sign separately before taking the final floor.
    c0 = Fr(15265, 100000)
    c1 = Fr(11750, 100000*k)
    c2 = Fr(15, 1000*k*k) + Fr(1, 10*k*p) + Fr(103, 1000*p*p)
    lower = int(S * (c0 + c1*x - c2*y*y))
    high = y * (c0 + c1*y - c2*x*x)
    loss = x * Fr(lower, S)
    assert y/400 <= loss <= high <= k
    q = MU * multiplier / R
    for i in range(1, 14):
        q *= Fr((k+i)*p, (p-i)*R)
    gain = loss - COST - (k-loss)*(1-credit)*q - y*rate
    upper = high - COST - (k-high)*q
    assert upper >= 0
    return gain, upper/x, k-loss


def main():
    if not __debug__:
        raise RuntimeError("enable Python assertions")
    assert COST == Fr(31064075674436822667, 24544617969169203200)
    assert MU == Fr(15840157728839, 1125899906842624)
    n = 7566
    den = 76**n
    first = sum(75**(n-i)*comb(n, i) for i in range(66))
    second = first + sum(75**(n-i)*comb(n, i) for i in range(66, 80))
    assert COST > Fr(5, 4)
    assert 4*7500*first <= 5*den
    assert S*second >= 18500*den
    # Negative controls. The same probability does not certify either
    # of these two more demanding inequalities.
    assert 7500*first > den
    assert S*second < 19000*den
    for p, credit in [(6200, Fr(18500, S)), (7500, Fr(0))]:
        previous = 0
        for k in (63, 66):
            gain, top, remainder = certified(k, p, credit)
            if p == 6200:
                assert top < Fr(2454 if k == 63 else 2371, S) < Fr(1, 400)
            assert previous <= remainder
            previous = remainder
            assert gain > 0
            print(p, k, gain * 10**9 // 1)
    for p, lo, hi, denom, factor in [(6200, 59, 68, 14000, Fr(1)),
                                      (6100, 61, 66, 2000, Fr(62, 61)**13)]:
        previous = 0
        for k in (lo, hi):
            gain, _, remainder = certified(k, p, 0, Fr(1, denom), factor)
            assert previous <= remainder and gain > 0
            previous = remainder
            print(p, k, gain * 10**9 // 1)
    print("All endpoint tests passed. Local acceptance is a separate condition.")


if __name__ == "__main__":
    main()
