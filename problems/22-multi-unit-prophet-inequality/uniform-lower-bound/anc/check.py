"""Verify the exact scalar bounds and the union of the parameter regions.
Use outputs of the C++ verifiers from the same replay. All integer inputs
refer to the scales in the paper. No floating point operations are used.
"""
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("enable assertions")

S = 1 << 46
B = 10**12


def field(path):
    return [s.split() for s in Path(path).read_text().splitlines()]


def upper(k, m, amount, base):
    """Compare amount/S with D times the shifted loss polynomial."""
    a = k*m*(k+m)
    b = base*a - (1500*m*m + 10000*k*m + 10300*k*k)
    h = 11750*k*m*m
    return b > 0 and max(0, 100000*a*amount - S*h)**2*(k+m) <= (b*S)**2*k*m


def bound(k, m, K, M, amount):
    # A downward rounding of the surplus divided by the largest D on the box.
    # The initial shift of 1/400 has already been subtracted in 15015.
    a = k*m*(k+m)
    b = 15015*a - 1500*m*m - 10000*k*m - 10300*k*k
    h = 11750*k*m*m
    scale = 10**24
    low = isqrt(k*m*scale**2//(k+m))
    high = isqrt(K*M*scale**2//(K+M)) + 1
    numerator = (low*b + scale*h)*S - 100000*a*amount*scale
    return B//400 + numerator*B//(100000*a*high*S)


def rectangles(inputs, outputs, complete=True):
    assert 0 < len(inputs) == len(outputs) <= 100000
    sections = [[] for _ in range(6001)]
    gaps = []
    special = []
    for i, (plan, actual) in enumerate(zip(inputs, outputs), 1):
        k, K, m, M, R, width, stride, n, *menu = map(int, plan)
        j, c, z, fee = map(int, actual)
        assert 5 <= k <= K <= 192000 and 13 <= m <= M <= 6000
        assert 4 <= R <= 128 and 40 <= width <= 300 and 0 < stride <= 1024
        assert 0 <= n <= 64 and len(menu) == 2*n + 2
        assert j == i and min(z, fee) >= 0 and c > z+fee
        if (k, K, m, M) == (5, 5, 17, 17):
            assert (R, width, stride, n) == (50, 154, 1, 3)
            assert menu == [347981331, 0, 376979775, 152035363477, 405978220,
                            608141453907, 434976664, 1368318271291]
            assert 1000*(z + fee) < 354*S
            special.append(i)
        assert upper(k, m, c, 15250), ("lower estimate used for prices", i)
        assert upper(k, m, z+fee, 15015), ("insufficient margin", i)
        value = bound(k, m, K, M, z+fee)
        assert value >= B//400
        gaps.append((value, i, k, K, m, M))
        for t in range(m, M+1):
            sections[t].append((k, K))
    print("Rectangles", len(inputs))
    print("Least certified bound in trillionths, row and endpoints", *min(gaps))
    if not complete:
        return
    assert len(special) == 1
    print("Charged singleton below 354/1000 in row", special[0])
    count = 0
    for m in range(13, 6001):
        end = 44*m - 1 if m <= 3000 else 15
        index = 5
        for k, K in sorted(sections[m]):
            if index > end:
                break
            assert k <= index, ("hole at", index, m)
            index = max(index, K+1)
        assert index > end, ("missing end", index, m)
        count += end - 4
    print("Required pairs covered", count)


def bands(plan, outputs):
    assert len(plan) == len(outputs) > 0
    small, large, bounds = set(), [], []
    for i, (p, out) in enumerate(zip(plan, outputs), 1):
        assert len(p) == len(out) == 12 and out[:6] == [str(i)] + p[:5]
        l, u, a, b = map(int, p[1:5])
        loss, z, err, fee, index, gap = map(int, out[6:])
        assert 1 <= index <= int(p[8]) and min(loss, z, err, fee) >= 0
        assert gap == loss - (z+err+fee)*1024
        # The earlier polynomial has constant .15250 instead of .15265.
        assert gap*20000 >= 47*S, (i, gap)
        bounds.append((gap*B//S + 15*(B//100000), i))
        if p[0] == "S":
            assert 5 <= l <= u <= 720 and a in (3001, 6001) and b == 0
            assert a <= (6001 if u <= 15 else 3001)
            small.update(range(l, u+1))
        else:
            assert p[0] == "D" and 24 <= l < u <= 90 and 0 <= a < b <= 1000
            large.append((l, u, a, b))
    assert small == set(range(5, 721)) and F(721*3001, 721+3001) > 24**2
    times = sorted({24, 90} | {p for row in large for p in row[:2]})
    rates = sorted({0, 1000} | {p for row in large for p in row[2:]})
    cells = 0
    for s, t in zip(times, times[1:]):
        for p, q in zip(rates, rates[1:]):
            if 1000*t*t < 3001*p:
                continue
            assert any(l <= s and t <= u and a <= p and q <= b for l, u, a, b in large)
            cells += 1
    print("Regions, small capacities, tested cells", len(plan), len(small), cells)
    print("Least normalized margin in trillionths and row", *min(bounds))


def main(folder, rows, output):
    rectangles(field(folder/"rectangles.txt"), field(rows))
    bands(field(folder/"bands.txt"), field(output))


if __name__ == "__main__":
    main(*map(Path, sys.argv[1:]))
