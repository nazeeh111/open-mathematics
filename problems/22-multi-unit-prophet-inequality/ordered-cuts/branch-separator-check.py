"""Reconstruct the calibrated branches of finite-law Bellman comparators."""
from collections import defaultdict
from fractions import Fraction as F


def check(law, n, k):
    mean = sum(x * mass for x, mass in law)
    values = [[F(0)] * (k + 1)]
    for _ in range(n):
        old = values[-1]
        values.append([F(0)] + [
            sum(mass * max(old[j], x + old[j-1]) for x, mass in law)
            for j in range(1, k + 1)])
    r = n - k
    prices = {(a, b): values[n-a-b-1][k-a] - values[n-a-b-1][k-a-1]
              for a in range(k) for b in range(r)}

    def comparator(z):
        ones = [j + sum(prices[j, b] >= z for b in range(r)) for j in range(k)]
        return tuple(int(t in ones) for t in range(n))

    pivot = comparator(mean)
    assert pivot[-1] == 1
    levels = sorted({F(0), *(x for x, _ in law), *prices.values()})
    residual, via_selection, left_cap, right_cap = [defaultdict(F) for _ in range(4)]
    dual = F(0)
    for low, high in zip(levels, levels[1:]):
        z = (low + high) / 2
        q = sum(mass for x, mass in law if x > z)
        word = comparator(z)
        branch = word[-1]
        assert branch == (z <= mean)
        a = b = interior_rejections = 0
        for t, bit in enumerate(word, 1):
            a += bit
            b += 1 - bit
            middle = sum(pivot[:t])
            assert a <= middle if branch else a >= middle
            if not a or not b:
                continue
            key = (a, b)
            assert bit == (z <= prices[a-1, b-1])
            error = (high-low) * (bit-q)
            residual[key] += error
            via_selection[key] += branch * error
            left_cap[key] += branch * (high-low) * (1-q)
            right_cap[key] += (1-branch) * (high-low) * q
            interior_rejections += 1-bit
        dual += (high-low) * q * (k + interior_rejections)
    assert dual == values[n][k]
    for key in residual:
        assert residual[key] == 0
        assert via_selection[key] == min(left_cap[key], right_cap[key])
        if via_selection[key] > 0:
            a, b = key
            assert sum(pivot[:a+b]) == a


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    tests = [
        [(F(1), F(1))],
        [(F(0), F(1, 5)), (F(1, 2), F(3, 5)), (F(1), F(1, 5))],
        [(F(0), F(7, 12)), (F(2), F(1, 3)), (F(9), F(1, 12))],
    ]
    count = 0
    for law in tests:
        for n in range(2, 14):
            for k in range(1, n):
                check(law, n, k)
                count += 1
    print(f"{count} exact Bellman duals satisfy calibration and separator saturation")
