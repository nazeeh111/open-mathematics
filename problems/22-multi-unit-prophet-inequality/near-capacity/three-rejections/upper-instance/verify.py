"""Certify the uniform additive lower bound for three selections."""

from fractions import Fraction
from math import comb, factorial


CAPACITY = 3
COARSE_STEPS = 16_384
HORIZON_CUTOFF = 10_000
TARGET = Fraction("0.222")
OBSERVATION_SCALE = 1000
VALUE_SCALE = 10**12
# Each pair is a reward numerator and a rate numerator over OBSERVATION_SCALE.
ATOMS = ((321, 2503), (475, 1938), (582, 1015), (1000, 1696))


def online_upper(horizon=COARSE_STEPS):
    values = [(reward * (VALUE_SCALE // OBSERVATION_SCALE), rate) for reward, rate in ATOMS]
    denominator = OBSERVATION_SCALE * horizon
    assert VALUE_SCALE % OBSERVATION_SCALE == 0
    assert sum(rate for _, rate in values) <= denominator
    previous = [0] * (CAPACITY + 1)
    for _ in range(horizon):
        next_values = [0]
        for j in range(1, CAPACITY + 1):
            threshold = previous[j] - previous[j - 1]
            numerator = sum(rate * max(0, reward - threshold) for reward, rate in values)
            increment = (numerator + denominator - 1) // denominator
            next_values.append(previous[j] + increment)
        previous = next_values
    return Fraction(previous[CAPACITY], VALUE_SCALE)


def prophet_lower():
    total = Fraction(0)
    previous_reward = 0
    for i, (reward, _) in enumerate(ATOMS):
        gap = Fraction(reward - previous_reward, OBSERVATION_SCALE)
        rate = Fraction(sum(rate for _, rate in ATOMS[i:]), OBSERVATION_SCALE)
        positive_series = sum(rate**j / factorial(j) for j in range(41))
        deficit = sum((CAPACITY - j) * rate**j / factorial(j) for j in range(CAPACITY))
        total += gap * (CAPACITY - deficit / positive_series)
        previous_reward = reward
    return total



def finite_prophet(horizon):
    """Exact expected top-three sum for the listed law at this horizon."""
    denominator = OBSERVATION_SCALE * horizon
    denominator_power = denominator**horizon
    numerator = 0
    previous_reward = 0
    for i, (reward, _) in enumerate(ATOMS):
        rate = sum(rate for _, rate in ATOMS[i:])
        deficit = sum(
            (CAPACITY - j) * comb(horizon, j) * rate**j * (denominator - rate)**(horizon - j)
            for j in range(CAPACITY)
        )
        numerator += (reward - previous_reward) * (CAPACITY * denominator_power - deficit)
        previous_reward = reward
    return Fraction(numerator, OBSERVATION_SCALE * denominator_power)


def mean_exposure():
    return Fraction(sum(reward * rate for reward, rate in ATOMS), OBSERVATION_SCALE**2)


def finite_ratio_upper(horizon):
    """Rational upper bound for val(horizon - 3, horizon) using the complement."""
    assert horizon * OBSERVATION_SCALE >= sum(rate for _, rate in ATOMS)
    prophet = finite_prophet(horizon)
    denominator = horizon - mean_exposure() - CAPACITY + prophet
    return 1 - (prophet - online_upper(horizon)) / denominator

def main():
    if not __debug__:
        raise SystemExit("Run without Python optimization (-O).")
    intensity = Fraction(sum(rate for _, rate in ATOMS), OBSERVATION_SCALE)
    exposure = mean_exposure()
    assert intensity <= min(COARSE_STEPS, HORIZON_CUTOFF)
    assert exposure > 0
    gap_without_remainder = prophet_lower() - online_upper()
    assert gap_without_remainder - CAPACITY * exposure / HORIZON_CUTOFF > TARGET
    assert gap_without_remainder - CAPACITY * exposure / 600 > Fraction(1, 5)
    for horizon in range(23, 600):
        assert finite_prophet(horizon) - online_upper(horizon) > Fraction(1, 5), horizon
    print("Additive gap > 1/5 for every horizon N >= 23.")
    print(f"Additive gap > {TARGET} for every horizon N >= {HORIZON_CUTOFF}.")


if __name__ == "__main__":
    main()
