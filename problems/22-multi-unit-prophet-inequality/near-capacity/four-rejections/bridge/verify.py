"""Exact endpoint arithmetic for the fourth adjacent comparison at large k."""

from fractions import Fraction as Q
from math import factorial
from pathlib import Path
from runpy import run_path


DIRECTORY = Path(__file__).resolve().parent.parent
MINIMUM = 1000
LAYER_CAP = 13
FINITE_CONSTANT = Q(4)
TAIL = Q(3, 10000)
EXP_ONE_LOWER = Q(8, 3)


def peak_upper(power):
    """Bound the maximum of u**power exp(-u) over u >= 0."""
    return (power / EXP_ONE_LOWER)**power


def reserve_upper(k):
    return sum(Q(2, i - 2) for i in range(k, k + 3))


def main():
    if not __debug__:
        raise SystemExit("Run without Python optimization (-O).")
    short = run_path(str(DIRECTORY / "three-savings" / "verify.py"))
    long = run_path(str(DIRECTORY / "four-savings" / "verify.py"))
    short["main"]()

    # e > 1 + 1 + 1/2 + 1/6 = 8/3.
    excess_constant = (
        4 * peak_upper(2) + 2 * peak_upper(3) + peak_upper(4) / 2
    ) / 2
    assert excess_constant < FINITE_CONSTANT
    exponential_lower = sum(Q(LAYER_CAP**j, factorial(j)) for j in range(41))
    deficit = 3 + 2 * LAYER_CAP + Q(LAYER_CAP**2, 2)
    assert deficit / exponential_lower < TAIL
    reserve_increment = (
        peak_upper(1) + peak_upper(2)
        + Q(MINIMUM - 1, 2 * (MINIMUM - 2)) * peak_upper(3)
    )
    assert reserve_increment < 2

    W = Q(sum(reward * rate for reward, rate in long["ATOMS"]), long["SCALE"]**2)
    assert W > 4
    assert long["prophet_lower"]() - long["online_upper"]() > long["TARGET"]
    short_gap_upper = short["LIMIT"] + max(
        FINITE_CONSTANT / (MINIMUM - LAYER_CAP), TAIL
    ) + reserve_upper(MINIMUM)
    long_gap_lower = long["TARGET"] - 4 * W / (MINIMUM + 4)
    assert short_gap_upper < long_gap_lower
    print(
        f"k >= {MINIMUM}: short additive regret < {float(short_gap_upper):.9f}, "
        f"long hard-law regret > {float(long_gap_lower):.9f}."
    )


if __name__ == "__main__":
    main()
