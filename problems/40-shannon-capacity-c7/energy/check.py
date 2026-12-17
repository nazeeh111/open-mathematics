"""Rational checks of the example and sample applications of the moment bound.

The all-powers statements are proved in main.tex. The finite tests here
do not assume or establish an entropy floor. Run with Python 3.11+.
"""
from fractions import Fraction as F
from itertools import product, combinations
from random import Random

if not __debug__:
    raise RuntimeError("Enable assertions")


def cubic(v):
    return v**3 + 7*v**2 - 49*v + 49


def example():
    lo, hi = F(700, 211), F(33177, 10000)
    assert 3 < lo < hi < F(7, 2)
    assert cubic(lo) < 0 < cubic(hi)
    assert (7/lo-1)/2 == F(111, 200)
    assert F(6, 5) * F(37, 40)**50 < F(1, 40)
    assert (F(1, 10) - F(1, 40))/50 == F(3, 2000)
    assert hi/(1+F(3, 2000)) < F(3313, 1000)
    # Verify the C5 example by testing all unordered pairs.
    for d in (1, 2, 3):
        words = [sum(((v, 2*v % 5) for v in row), ()) for row in product(range(5), repeat=d)]
        assert len(words) == 5**d
        for p, q in combinations(words, 2):
            assert any((x-y)%5 in (2, 3) for x, y in zip(p, q, strict=True))
    print("Example arithmetic and three powers of the five-word pentagon code pass")


def up(value, den, exponent, grid=10**26):
    """Upper round a rational raised to exponent/den on the grid."""
    v = value**exponent * grid**den
    low, high = 0, 1
    while high**den < v:
        high *= 2
    while high-low > 1:
        a = (low+high)//2
        if a**den >= v:
            high = a
        else:
            low = a
    assert low**den < v <= high**den
    return F(high, grid)


def hamming(x, y):
    if any((a-b)%7 in (2, 3, 4, 5) for a, b in zip(x, y, strict=True)):
        return None
    return sum(a != b for a, b in zip(x, y, strict=True))


def test(words, counts, s, k, d):
    # Use a rational u' slightly below u and the corresponding larger
    # ceiling. This avoids floating-point algebraic or radical inputs.
    u = F(11099, 20000)
    theta = 7/(1+2*u)
    assert 3 < theta < F(7,2) and cubic(theta) > 0
    assert 0 < k < d and u < s <= 1
    # Rounding t upwards maintains C <= B^lambda T^(1-lambda).
    t = up(u**d/s**k, d-k, 1)
    assert 0 < t < u and u**d <= s**k * t**(d-k)
    assert len(words) == len(set(words)) == len(counts)
    n = len(words[0])
    p = [F(i, sum(counts)) for i in counts]
    assert min(p) > 0 and sum(p) == 1
    row = (1+2*t)**n
    S = [sum(v*s**z for y, v in zip(words, p, strict=True)
             if (z := hamming(x, y)) is not None) for x in words]
    E = sum(x*y for x, y in zip(p, S, strict=True))
    upper = sum(up(x/h, d, k) for x, h in zip(p, S, strict=True))
    bound = theta**(n*d) * row**(d-k)
    assert upper**d <= bound
    # The order 2k/(d+k) energy consequence follows on clearing powers.
    assert sum(up(x, d+k, 2*k) for x in p)**(d+k) <= bound * E**k
    if len(set(S)) == 1:
        assert sum(up(x, d, k) for x in p)**d <= bound*E**k
    return int(len(set(S)) == 1)


def audit():
    rng = Random(767)
    runs = 0
    constant = 0
    for n in (1, 2, 3, 4):
        data = [([tuple(x) for x in product((0, 2, 4), repeat=n)], None)]
        universe = list(product(range(7), repeat=n))
        for _ in range(4):
            choices = rng.sample(universe, min(19, 7**n))
            data.append((choices, [rng.randrange(1, 24) for _ in choices]))
        for s in (F(3, 5), F(1)):
            for k, d in ((1, 2), (1, 3), (4, 5)):
                for words, counts in data:
                    constant += test(words, counts or [1]*len(words), s, k, d)
                    runs += 1
    print(runs, "rational moment tests,", constant, "constant potentials")


if __name__ == "__main__":
    example()
    audit()
