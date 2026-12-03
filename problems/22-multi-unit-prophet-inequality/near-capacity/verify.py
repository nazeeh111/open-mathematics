"""Verify rational constants for the near-capacity comparison."""
from fractions import Fraction as Q
from math import factorial


if not __debug__:
    raise RuntimeError("Run this verifier with Python assertions enabled.")

def ceil_fraction(value):
    return -(-value.numerator // value.denominator)


def drift_lower(x):
    # The positive-term expansion of -log(x) on 0 < x <= 1.
    return x * (1 + sum((1 - x) ** exponent / exponent
                        for exponent in range(1, 41)))


beta = Q(1, 8)
target = Q(11, 20)
width = target / 100
scale = 10**9
upper_sum_units = sum(
    ceil_fraction(scale * width / (beta + drift_lower(index * width)))
    for index in range(100)
)
assert Q(upper_sum_units, scale) < Q(979, 1000)
assert beta + drift_lower(target) > 1

horizon = 10_000
rate_high = Q(11, 10)
rate_mid = Q(7, 2)
value_mid = Q(9, 20)
rate = rate_high + rate_mid
first, second = 0, 0
for _ in range(horizon):
    def step(value, previous):
        increment = (
            rate_high * max(0, scale - (value - previous))
            + rate_mid * max(0, scale * value_mid - (value - previous))
        ) / horizon
        return value + ceil_fraction(increment)

    first, second = step(first, 0), step(second, first)
assert Q(second, scale) < Q(1251, 1000)


def poisson_cap_lower(mean):
    exp_lower = sum(mean**degree / factorial(degree) for degree in range(31))
    return 2 - (2 + mean) / exp_lower


offline_lower = (
    (1 - value_mid) * poisson_cap_lower(rate_high)
    + value_mid * poisson_cap_lower(rate)
)
assert offline_lower > Q(701, 500)

minimum_horizon = 5000
offline_error = rate**2 / (minimum_horizon - rate)
online_error = rate**2 * (Q(1, minimum_horizon) + Q(1, horizon))
assert Q(701, 500) - offline_error - Q(1251, 1000) - online_error > Q(7, 50)

# Multiply both relative-regret bounds by k. The hard-law side increases in k
# and the upper bound for one rejection decreases in k.
minimum_k = 5000
assert Q(7, 50) * Q(minimum_k, minimum_k + 2) > beta + Q(1, minimum_k + 1)
print("Verified strict comparison from k+1 to k+2 for every k >= 5000.")
