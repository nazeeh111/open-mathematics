"""Exact finite complement to the one-selection deletion comparison."""

from fractions import Fraction as Q
from math import exp, factorial, log
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).resolve().parent
SCALAR = run_path(str(HERE.parents[2] / "extremal/single-unit-transfer/verify.py"))
SCALE = SCALAR["SCALE"]
STEP = SCALAR["BRACKET_STEP"]


def floor_root(value, degree):
    if value == 0:
        return 0
    # A float only nominates a search interval. Integer comparisons validate it.
    estimate = max(1, round(exp(log(value) / degree)))
    corrected = ((degree - 1) * estimate + value // estimate**(degree - 1)) // degree
    if corrected**degree <= value < (corrected + 1)**degree:
        return corrected
    low, high = max(0, estimate - 10**7), estimate + 10**7
    if low**degree > value:
        low = 0
    if high**degree <= value:
        high = 1 << ((value.bit_length() + degree - 1) // degree)
    while high - low > 1:
        middle = (low + high) // 2
        if middle**degree <= value:
            low = middle
        else:
            high = middle
    return low


def orbit(n, parameter_low, parameter_high):
    lower = upper = 0
    parameter_scale = SCALE ** (n - 1)
    result = [(lower, upper)]
    for _ in range(n):
        lower_power = parameter_low * parameter_scale + n * SCALE * lower ** (n - 1)
        upper_power = parameter_high * parameter_scale + n * SCALE * upper ** (n - 1)
        lower = floor_root(lower_power // (n - 1), n)
        upper = floor_root(upper_power // (n - 1), n) + 1
        result.append((lower, upper))
    return result


def survivors(n):
    if n == 1:
        return [(Q(1), Q(1))]
    guess = SCALAR["approximate_parameter"](n)
    a_low, a_high = guess - STEP, guess + STEP
    if not orbit(n, a_low, a_low)[-1][1] < SCALE < orbit(n, a_high, a_high)[-1][0]:
        raise ValueError("parameter bracket failed")
    intervals = orbit(n, a_low, a_high)
    low_scale = Q(n * SCALE, SCALE + a_high)
    high_scale = Q(n * SCALE, SCALE + a_low)
    result = []
    for (u, v), (a, b) in zip(intervals, intervals[1:]):
        low = low_scale * (Q(a, SCALE) ** (n - 1) - Q(v, SCALE) ** (n - 1))
        high = high_scale * (Q(b, SCALE) ** (n - 1) - Q(u, SCALE) ** (n - 1))
        result.append((low, high))
    result[-1] = (Q(1), Q(1))
    return result


def main():
    previous = survivors(1)
    for n in range(1, 128):
        next_survivors = survivors(n + 1)
        if any(low < next_survivors[i][1] or high > next_survivors[i+1][0]
               for i, (low, high) in enumerate(previous)):
            raise ValueError(f"interlacing certificate failed at {n}")
        previous = next_survivors
    if orbit(100, (SCALE + 2) // 3, (SCALE + 2) // 3)[-1][1] >= SCALE:
        raise ValueError("a_100 > 1/3 was not certified")
    e5 = sum(Q(5**j, factorial(j)) for j in range(16))
    e5 += 3 * Q(5**16, 2 * factorial(16))
    if not (
        Q(9, 10)**100 * 297 < 1
        and sum(Q(11, 10)**j / factorial(j) for j in range(6)) > 3
        and e5 < 150
        and Q(14 * 129, 3 * 128) < Q(24, 5)
    ):
        raise ValueError("analytic cutoff constants failed")
    print("Exact optimal-flow interlacing certified for every 1 <= n < 128.")


if __name__ == "__main__":
    main()
