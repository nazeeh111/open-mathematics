"""Exact checks outside the strip and enumeration of the finite remainder."""

from fractions import Fraction as F
from pathlib import Path
from runpy import run_path


def check(test, part):
    if not test:
        raise ArithmeticError(part)


def endpoints():
    grid = run_path(str(Path(__file__).resolve().with_name("grid.py")))
    low = F(319, 1000)
    charge = (F(47, 100) ** 2 + F(3635, 10000) + F(895, 10000)) * F(5, 14)
    check(F(49, 50) ** 641 * (2 + F(640, 50)) < F(1, 10000), "first hinge")
    check(low - F(23, 98) * (low + F(1, 10000)) - charge > F(3, 1000), "two slots")
    print("Two selections, forced suffix and charge verified")
    for m, c in [(13, 509616983053), (14, 530704103884)]:
        _, cols = grid["terms"](m, 32, 999999, 10**6)
        check(cols[-1][-1] == c, "affine root")
        check(m * len(cols[0]) == sum(map(len, cols)), "affine rows")
        ratio = F(15265, 100000) - F(103, 1000 * m) - F(1, 400)
        size2 = F(125000 * m, 125000 + m)
        check(ratio > 0 and F(c, 10**12) ** 2 < ratio**2 * size2, "affine comparison")
        print("Affine budget and root in trillionths", m, c)
    check(F(399, 1000) ** 2 * F(7, 54) < F(143657, 10**6) ** 2, "polynomial bound")
    for m in (15, 4449):
        check(
            F(15265, 100000) - F(103, 1000 * m) - F(143657, 10**6) * (1 + F(m, 250000))
            > F(1, 500),
            "large capacity",
        )
    check(4450 * (1 - F(4450, 130000)) > F(131, 2) ** 2, "central region")
    check(F(69, 10000) - F(32, 100) * F(2, 131) > F(1, 500), "fourth moment")
    print("Polynomial and fourth-moment comparisons verified")


def count():
    pairs = 0
    high_k = 0
    for m in range(13, 130000 - 5):
        # N<130000 and the complement of the sector covered by the polynomial test.
        k = min(129999 - m, 8 * m + (639 if m < 57 else -1))
        if m > 2500:
            k = min(k, (2500 * m - 1) // (m - 2500))
        check(k >= 5 and k * m < 2500 * (k + m), "lower and upper counts")
        pairs += k - 4
        high_k = max(high_k, k)
    check((pairs, high_k) == (383369970, 22495), "count")
    print("Remaining pairs", pairs, "largest k", high_k)


if __name__ == "__main__":
    endpoints()
    count()
