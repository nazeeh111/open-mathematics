"""Rational lower certificate for bounded additive regret with five slots."""

from fractions import Fraction as Q
from math import comb, factorial


CAPACITY = 5
SCALE = 1000
GRID = 10**12
STEPS = 32768
ATOMS = ((214, 2244), (365, 1695), (456, 1535), (515, 1489), (635, 1009), (1000, 2959))
EXPOSURE = Q(sum(reward * rate for reward, rate in ATOMS), SCALE**2)
TARGET = Q("0.3114")
FINITE_TARGET = Q("0.310")
FINITE_CUTOFF = 25000


def online_upper(steps=STEPS):
    denominator = steps * SCALE
    assert sum(rate for _, rate in ATOMS) <= denominator
    assert GRID % SCALE == 0
    values = [0] * (CAPACITY + 1)
    for _ in range(steps):
        old = values
        values = [0]
        for j in range(1, CAPACITY + 1):
            threshold = old[j] - old[j - 1]
            increment = sum(rate * max(0, reward * (GRID // SCALE) - threshold)
                            for reward, rate in ATOMS)
            values.append(old[j] + (increment + denominator - 1) // denominator)
    return Q(values[-1], GRID)


def prophet_lower():
    value = Q(0)
    previous = 0
    for i, (reward, _) in enumerate(ATOMS):
        rate = Q(sum(rate for _, rate in ATOMS[i:]), SCALE)
        exponential = sum(rate**j / factorial(j) for j in range(65))
        deficit = sum((CAPACITY - j) * rate**j / factorial(j) for j in range(CAPACITY))
        value += Q(reward - previous, SCALE) * (CAPACITY - deficit / exponential)
        previous = reward
    return value


def finite_prophet(horizon):
    assert horizon >= CAPACITY and horizon * SCALE >= sum(rate for _, rate in ATOMS)
    value = Q(0)
    previous = 0
    for i, (reward, _) in enumerate(ATOMS):
        q = Q(sum(rate for _, rate in ATOMS[i:]), SCALE * horizon)
        deficit = sum((CAPACITY - j) * comb(horizon, j) * q**j * (1-q)**(horizon-j)
                      for j in range(CAPACITY))
        value += Q(reward - previous, SCALE) * (CAPACITY - deficit)
        previous = reward
    return value


def finite_ratio_upper(horizon):
    """Upper certificate at horizon N for N−5 original selections."""
    prophet = finite_prophet(horizon)
    denominator = horizon - EXPOSURE - CAPACITY + prophet
    assert denominator > 0
    return 1 - (prophet - online_upper(horizon)) / denominator


def main():
    if not __debug__:
        raise SystemExit("Run without Python optimization (-O).")
    gap = prophet_lower() - online_upper()
    assert gap > TARGET, float(gap)
    assert gap - CAPACITY * EXPOSURE / FINITE_CUTOFF > FINITE_TARGET
    print(f"Poisson bounded five-selection regret > {float(TARGET):.4f}.")
    print(f"Finite additive gap > {float(FINITE_TARGET):.3f} for all N >= {FINITE_CUTOFF}.")


if __name__ == "__main__":
    main()
