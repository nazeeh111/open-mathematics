"""Exact finite bridge for the second interior horizon comparison."""

from fractions import Fraction as Q
from pathlib import Path
from runpy import run_path


SCALE = 10**12
START = 70
STOP = 10_000
PHASES = (0, 15, 30, 45, 60, 75, 87, 95, 100)
TWO = (1895, 2335, 3192, 3639, 4735, 6064, 8030, 10048)
ONE = (1100, 1169, 1340, 1556, 2753, 4150, 5357, 7089)
BENCHMARK_CUTOFF = 500
MAX_LAYER = 201
GRID_GAP = Q(1, 20)
INTERPOLATION = GRID_GAP**2 / 8
TARGET = Q(47, 250)


def ceiling(numerator, denominator):
    return -(-numerator // denominator)


def binary_power(base, exponent, rounding):
    """A fixed-point power, rounded consistently in one direction."""
    result = SCALE
    while exponent:
        if exponent % 2:
            result = rounding(result * base, SCALE)
        exponent //= 2
        if exponent:
            base = rounding(base * base, SCALE)
    return result


def downward(numerator, denominator):
    return numerator // denominator


def survival_interval(n, rate, length):
    denominator = 1000 * n
    numerator = SCALE * (denominator - rate)
    low = binary_power(downward(numerator, denominator), length, downward)
    high = binary_power(ceiling(numerator, denominator), length, ceiling)
    return low, high


def selection_masses(n):
    """Return lower bounds, in SCALE units, for the 16 phase-selection masses."""
    one_lo = one_hi = 0
    two_lo = two_hi = SCALE
    masses = []
    for phase, (a, b) in enumerate(zip(TWO, ONE)):
        length = n * PHASES[phase + 1] // 100 - n * PHASES[phase] // 100
        a_lo, a_hi = survival_interval(n, a, length)
        b_lo, b_hi = survival_interval(n, b, length)
        two_next_lo = two_lo * a_lo // SCALE
        two_next_hi = ceiling(two_hi * a_hi, SCALE)
        # a/(a-b) times the difference of survival powers is nonnegative.
        one_next_lo = (
            one_lo * b_lo // SCALE
            + a * two_lo * max(0, b_lo - a_hi) // ((a - b) * SCALE)
        )
        one_next_hi = (
            ceiling(one_hi * b_hi, SCALE)
            + ceiling(a * two_hi * (b_hi - a_lo), (a - b) * SCALE)
        )
        select_two = max(0, two_lo - two_next_hi)
        select_one = max(0, one_lo + select_two - one_next_hi)
        masses.extend((select_two, select_one))
        one_lo, one_hi = one_next_lo, one_next_hi
        two_lo, two_hi = two_next_lo, two_next_hi
    return masses


def coefficient_rows():
    rates = tuple(rate for pair in zip(TWO, ONE) for rate in pair)
    return [
        [min(SCALE, SCALE * 50 * grid // rate) for rate in rates]
        for grid in range(MAX_LAYER + 1)
    ]


def benchmark_upper(n):
    """Upper bound B_n(z/n) on the scaled grid, in SCALE units."""
    n = min(n, BENCHMARK_CUTOFF)
    denominator = 20 * n
    power = denominator**n
    result = []
    for grid in range(MAX_LAYER + 1):
        survival = denominator - grid
        deficit = (2 * survival + n * grid) * survival ** (n - 1)
        result.append(2 * SCALE - SCALE * deficit // power)
    return result


def main():
    if not __debug__:
        raise SystemExit("Run without Python optimization (-O).")
    hard = run_path(str(Path(__file__).resolve().parents[1] / "upper-instance" / "verify.py"))
    assert hard["mean_exposure"]() > 3
    continuum_constant = hard["prophet_lower"]() - hard["online_upper"]()
    stable_benchmark = benchmark_upper(BENCHMARK_CUTOFF)
    rows = coefficient_rows()
    grid_slack = (TARGET - INTERPOLATION) * SCALE
    slack_units = grid_slack.numerator // grid_slack.denominator
    for k in range(START, STOP):
        masses = selection_masses(k)
        benchmark = benchmark_upper(k) if k < BENCHMARK_CUTOFF else stable_benchmark
        for coeff, prop in zip(rows, benchmark):
            selected = sum(m * c for m, c in zip(masses, coeff)) // SCALE
            assert prop - selected <= slack_units, k
        assert 2 * SCALE - sum(masses) <= TARGET * SCALE, k
        reserve_loss = Q(15, 16) * (Q(1, k - 1) + Q(1, k))
        horizon = k + 3
        if horizon < 600:
            hard_gap = hard["finite_prophet"](horizon) - hard["online_upper"](horizon)
        else:
            hard_gap = continuum_constant - 3 * hard["mean_exposure"]() / horizon
        assert hard_gap > TARGET + reserve_loss, k
    print(f"Verified the second interior comparison for {START} <= k < {STOP}.")


if __name__ == "__main__":
    main()
