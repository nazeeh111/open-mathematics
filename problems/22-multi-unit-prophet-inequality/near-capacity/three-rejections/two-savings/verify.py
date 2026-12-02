"""Exact lower coverage of a two-selection policy in a marked Poisson stream."""
from fractions import Fraction as Q
from math import factorial

# First component is for one remaining slot, second for two.
RATES = [(Q(a, 10), Q(b, 10)) for a, b in
         [(11, 19), (11, 23), (13, 26), (14, 34),
          (16, 37), (30, 48), (42, 52), (62, 89)]]
CAP = Q(9)
LIMIT = Q(188, 1000)


def exp_neg_lower(x, degree):
    """Odd Taylor polynomial, with nonnegative remainder on x >= 0."""
    if degree % 2 != 1 or x < 0:
        raise ValueError("require odd degree and x >= 0")
    term = total = Q(1)
    for i in range(1, degree + 1):
        term *= -x / i
        total += term
    return total


def exposure_bounds():
    duration = Q(1, len(RATES))
    mean = CAP * duration
    exp_lower = exp_neg_lower(mean, 21)
    assert exp_lower > 0
    probabilities = [exp_lower * mean**d / factorial(d) for d in range(17)]
    two, one = Q(1), Q(0)
    exposures = []
    for r1, r2 in RATES:
        # Truncate the number of proposals in this phase, always rounding
        # probabilities and nonnegative rewards downward.
        end_two = end_one = mass_two = mass_one = Q(0)
        pre_two = pre_one = Q(0)
        current_two, current_one = two, one
        for weight in probabilities:
            end_two += weight * current_two
            end_one += weight * current_one
            mass_two += weight * pre_two
            mass_one += weight * pre_one
            pre_two += current_two
            pre_one += current_one
            current_two, current_one = (
                current_two * (1 - r2 / CAP),
                current_one * (1 - r1 / CAP) + current_two * r2 / CAP,
            )
        exposures.extend([(r1, mass_one / CAP), (r2, mass_two / CAP)])
        two, one = end_two, end_one
    return exposures


def verify():
    exposures = exposure_bounds()
    # Fixed-point outward rounding keeps the per-layer arithmetic small.
    scale = 10**12
    lower = [(rate, Q(int(weight * scale), scale)) for rate, weight in exposures]

    def coverage(z):
        return sum(weight * min(z, rate) for rate, weight in lower)

    step = Q(1, 20)
    grid = [j * step for j in range(int(CAP / step) + 1)]
    # Linear interpolation error for P(z)=2-(2+z)exp(-z) since |P''|<=1.
    interpolation = step**2 / 8
    for z in grid:
        upper = 2 - (2 + z) * exp_neg_lower(z, 51)
        assert upper - coverage(z) + interpolation < LIMIT, z
    assert 2 - coverage(CAP) < LIMIT
    print("Every Poisson layer, including the unbounded tail, has deficit < 0.188.")


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Run this verifier with assertions enabled.")
    verify()
