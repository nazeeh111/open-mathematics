"""Exact arithmetic for the large-capacity fifth diagonal."""

from fractions import Fraction as Q
from math import factorial
from pathlib import Path
from runpy import run_path

ROOT = Path(__file__).resolve().parent.parent
CUTOFF = 1700
SHORT = Q(286, 1000)
LONG = Q(3114, 10000)


def peak_upper(power):
    # The exact peak is (power/e)**power.
    return (Q(power) / Q(27, 10))**power


def main():
    if not __debug__:
        raise SystemExit("Run without Python optimization (-O).")
    k = CUTOFF
    assert sum(Q(1, factorial(j)) for j in range(5)) > Q(27, 10)
    # Equal-mean smoothing estimate, summed over t >= k.
    assert peak_upper(5) * Q(k + 1, k - 4)**5 / 12 < 2
    # Increment of the prophet when each of the four reserved draws is restored.
    assert sum(peak_upper(j + 1) * Q(k, k - 3)**j / factorial(j)
               for j in range(4)) < Q(5, 2)

    short = run_path(str(ROOT / "four-savings/verify.py"))
    long = run_path(str(ROOT / "five-savings/verify.py"))
    short["main"]()
    assert short["LIMIT"] <= SHORT
    exposure = long["EXPOSURE"]
    assert exposure > 5
    assert sum(rate for _, rate in long["ATOMS"]) <= long["SCALE"] * (k + 5)
    assert long["prophet_lower"]() - long["online_upper"]() > LONG
    short_upper = SHORT + Q(2, k) + Q(10, k - 3)
    long_lower = LONG - 5 * exposure / (k + 5)
    assert short_upper < long_lower
    print(f"k >= {k}: short additive regret < {float(short_upper):.9f}; "
          f"long hard-law regret > {float(long_lower):.9f}.")


if __name__ == "__main__":
    main()
