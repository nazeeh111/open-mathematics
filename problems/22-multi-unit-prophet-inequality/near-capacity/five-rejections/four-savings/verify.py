"""Exact upper bound on bounded four-selection Poisson additive regret."""

from fractions import Fraction as Q
from math import factorial


CAPACITY = 4
CAP = Q(15)
LIMIT = Q(286, 1000)
SCALE = 10**12
# Each row is (one, two, three, four remaining slots), in units of 1/1000.
RATES = tuple(tuple(Q(rate, 1000) for rate in row) for row in (
    (2200, 2422, 2988, 3697),
    (2203, 2549, 3350, 4977),
    (2225, 2656, 4076, 5671),
    (2295, 3138, 5355, 6679),
    (2429, 4346, 6389, 7183),
    (2835, 6013, 6914, 9158),
    (4625, 7386, 9493, 10368),
    (8279, 10696, 13450, 14653),
))


def exp_neg_lower(x, degree):
    """Odd Taylor polynomial for exp(-x), a lower bound when x is nonnegative."""
    if degree % 2 != 1 or x < 0:
        raise ValueError("require nonnegative input and odd degree")
    term = total = Q(1)
    for i in range(1, degree + 1):
        term *= -x / i
        total += term
    return total


def round_down(x):
    return Q(x * SCALE // 1, SCALE)


def phase_lower_bounds():
    """Return rates and lower occupation times for each phase and slot."""
    count_mean = CAP / len(RATES)
    zero_probability = exp_neg_lower(count_mean, 25)
    assert zero_probability > 0
    counts = [
        zero_probability * count_mean**count / factorial(count)
        for count in range(23)
    ]
    current = [Q(0)] * CAPACITY + [Q(1)]
    exposures = []
    for rates in RATES:
        assert len(rates) == CAPACITY and all(0 < rate <= CAP for rate in rates)
        accept = [Q(0)] + [rate / CAP for rate in rates]
        endpoint = [Q(0)] * (CAPACITY + 1)
        pre_sum = [Q(0)] * (CAPACITY + 1)
        visits = [Q(0)] * (CAPACITY + 1)
        for probability in counts:
            for slots in range(1, CAPACITY + 1):
                endpoint[slots] += probability * current[slots]
                visits[slots] += probability * pre_sum[slots]
                pre_sum[slots] += current[slots]
            # The exhausted state contributes no future selections.
            next_state = [Q(0)] * (CAPACITY + 1)
            for slots in range(1, CAPACITY + 1):
                next_state[slots] += (1 - accept[slots]) * current[slots]
                next_state[slots - 1] += accept[slots] * current[slots]
            current = next_state
        exposures.extend(
            (rate, round_down(visits[slots] / CAP))
            for slots, rate in enumerate(rates, start=1)
        )
        current = [Q(0)] + [round_down(value) for value in endpoint[1:]]
    return exposures


def main():
    if not __debug__:
        raise SystemExit("Run without Python optimization (-O).")
    exposures = phase_lower_bounds()

    def coverage(z):
        return sum(time * min(rate, z) for rate, time in exposures)

    step = Q(1, 50)
    interpolation = step**2 / 8
    max_grid_gap = Q(0)
    for i in range(int(CAP / step) + 1):
        z = i * step
        prophet_upper = 4 - (4 + 3 * z + z**2 + z**3 / 6) * exp_neg_lower(z, 65)
        gap = prophet_upper - coverage(z) + interpolation
        assert gap < LIMIT, z
        max_grid_gap = max(max_grid_gap, gap)
    tail_gap = 4 - coverage(CAP)
    assert tail_gap < LIMIT
    maximum = max(max_grid_gap, tail_gap)
    shown = -(-maximum.numerator * 10**6 // maximum.denominator)
    print(f"Four-slot Poisson deficit ≤ {shown}/10^6 < {LIMIT} at every layer.")


if __name__ == "__main__":
    main()
