"""Check all character bounds, short relation configurations, and block examples."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb

# n, m, denominator, scaled binomial coefficients, scaled corrections,
# lower bound rounded down.  The length of the coefficient tuple is d.
TABLE = (
    (3, 5, 1, (4,), (), 40),
    (4, 7, 1, (4, 30), (), 120),
    (5, 9, 1, (4, 255), (), 304),
    (5, 9, 1, (224, -220, 280), (), 364),
    (5, 10, 1, (700, -680, 680), (), 196),
    (6, 11, 1, (1560, -1550, 1610), (), 925),
    (6, 12, 4, (-5400, 11600, -14400, 13200), ((5, 7),), 580),
    (6, 13, 1, (4, 0, 60, 1090, -3684, 8180), (), 425),
    (7, 13, 1, (64, 2200, -4400, 6600), (), 2530),
    (7, 14, 1, (32100, -32000, 32000, -29100, 20650), (), 1647),
    (7, 15, 16, (-30400, 75200, -160000, 308000, -478400, 539200), ((7, 5),), 933),
    (8, 16, 1, (2106, 29280, -58550, 88060, -104660, 85890), (), 5002),
)
LAST = (8, 17, 3,
        tuple(3*a for a in (-45370, 95920, -167350, 238800, -255640, 162800)),
        ((7, 15), (8, 6), (9, 1)), 3396)


def character(m, z):
    # Independent expansion by convolution of the m local sums.
    p = [1]
    for i in range(m):
        v = 4 if i < z else -1
        p = [x + v*y for x, y in zip(p + [0], [0] + p)]
    return p


def calculate(row):
    n, m, den, coeff, corr, bound = row
    k = m-n
    assert 0 < len(coeff) <= k+1 and den > 0
    assert all(0 < j <= m and v >= 0 for j, v in corr)
    slacks = []
    for z in range(m-3):
        char = character(m, z)
        major = sum(x*comb(z, j) for j, x in enumerate(coeff)) - sum(
            x*char[j] for j, x in corr)
        # The four possible nonzero multiples of a relation give a
        # character sum 4 or -1. Use the larger loss.
        loss = max(-v*char[m] for v in (4, -1))
        assert loss == 4**(z + (m-z) % 2)
        slacks.append(major - den*loss)
    moments = [comb(m, j)*(5**(k-j)-1)//4 for j in range(len(coeff))]
    value = Fraction(den*4**m - sum(x*y for x, y in zip(coeff, moments))
                     - sum(x*character(m, m)[j]//4 for j, x in corr), den*5**k)
    assert int(value) == bound
    if m < 17:
        assert min(slacks) >= 0
    else:
        assert 3*value == Fraction(19903252622, 1953125)
        assert [s//(5**k) for s in slacks] == [0]*9 + [3,9,35,-31,-54]
        assert 3*value - 2040 > 3*2716
    print(f"n={n} m={m} d={len(coeff)} bound={value} minimum scaled slack={min(slacks)}")


def pairs():
    # Rescale entries to 1 off the intersection and on the first support.
    shapes = Counter()
    for j in range(3):
        for ratios in product(range(1, 5), repeat=j):
            a = (1,)*4 + (0,)*(4-j)
            b = ratios + (0,)*(4-j) + (1,)*(4-j)
            weights = tuple(sorted(
                sum((x + r*y) % 5 != 0 for x, y in zip(a, b))
                for r in range(1, 5)))
            shapes[j, weights] += 1
            if j == 0:
                assert weights == (8, 8, 8, 8)
            if j == 1:
                assert weights == (6, 7, 7, 7)
            if j == 2:
                assert weights in ((5, 5, 6, 6), (4, 6, 6, 6))
    # Every two distinct partitions with a distinguished first half
    # containing position zero. No third indicator can lie in their span.
    halves = [set((0,)+t) for t in combinations(range(1, 8), 3)]
    count = 0
    for a, b in combinations(halves, 2):
        cells = {(j in a, j in b) for j in range(8)}
        assert len(cells) == 4
        for x, y in product(range(1, 5), repeat=2):
            assert len({(x*i + y*j) % 5 for i, j in cells}) >= 3
        count += 1
    print("Pair weights", sorted(shapes.items()), "partition pairs", count)


def fibers():
    for n in range(1, 7):
        for x in product(range(5), repeat=n-1):
            v = x + (0,)  # Translate the last forbidden value to zero.
            e = 5 - len(set(v))
            c = sum(comb(k, 2) for k in Counter(v).values())
            assert n*e >= n*(5-n) + 2*c
            if n == 5:
                h = sum(v) % 5
                assert 2*e >= c - 2*(e == 4)
                assert 5*e >= 2*c + 3*(h != 0)
                if not h:
                    assert 3*e >= 2*c - 8*(e == 4)
    print("Translation-normalized fibers", sum(5**i for i in range(6)))


def blocks():
    for n in range(1, 9):
        def row(i):
            if i % 2:
                return tuple(int(j == i-1) - int(j == i) for j in range(n))
            return tuple(int(j in (i, i+1)) for j in range(n))
        matrix = tuple(row(i) for i in range(n))
        target = (0,)*(n-1) + (n % 2,)
        points = []
        for x in product(range(1, 5), repeat=n):
            if all(sum(a*b for a, b in zip(line, x)) % 5 != c
                   for line, c in zip(matrix, target)):
                points.append(x)
        extra = sum((x[0] != 2 if n == 1 else (x[1]-2*x[0]) % 5 != 0)
                    for x in points)
        assert len(points) == (3, 8, 24, 64, 192, 512, 1536, 4096)[n-1]
        assert extra == (2, 4, 12, 32, 96, 256, 768, 2048)[n-1]
        print("Order", n, "witnesses", len(points), "outside", extra)


def grid():
    for n, d, index, expected in [(3,4,4,24), (3,5,4,14), (5,7,5,96),
                                  (7,6,8,2560), (7,7,8,1728)]:
        box = (v for v in product(range(3, -1, -1), repeat=n) if sum(v) <= d)
        t = next(v for i, v in enumerate(box, 1) if i == index)
        bound = 4**n - sum(b*4**(n-1-i) for i, b in enumerate(t))
        assert bound == expected
        print("Grid", n, d, index, "tuple", t, "bound", bound)


if __name__ == "__main__":
    for item in (*TABLE, LAST):
        calculate(item)
    pairs()
    fibers()
    blocks()
    grid()
