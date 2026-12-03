"""Exact arithmetic certificates for the finite part of the first interior diagonal."""

from fractions import Fraction


if not __debug__:
    raise RuntimeError("Run this verifier with Python assertions enabled.")
SCALE = 10**10


def ceiling(numerator, denominator):
    return -(-numerator // denominator)


def scaled_power_upper(base, exponent):
    """Upper bound on SCALE * (base / SCALE)**exponent."""
    result = SCALE
    while exponent:
        if exponent % 2:
            result = ceiling(result * base, SCALE)
        base = ceiling(base * base, SCALE)
        exponent //= 2
    return result


def hard_law(k):
    n = k + 2
    if k == 3:
        high_rate, middle_rate, middle_value = 15, 25, 13
    else:
        high_rate, middle_rate, middle_value = 11, 35, 9
    # The two atom probabilities are rates divided by 10n, and the middle
    # atom has reward middle_value / 20.
    denominator = 10 * n
    middle = SCALE * middle_value // 20
    first, second = 0, 0
    for _ in range(n):
        first, second = (
            first + ceiling(
                high_rate * max(0, SCALE - first)
                + middle_rate * max(0, middle - first),
                denominator,
            ),
            second + ceiling(
                high_rate * max(0, SCALE - second + first)
                + middle_rate * max(0, middle - second + first),
                denominator,
            ),
        )

    def capped_count_lower(rate):
        base = ceiling(SCALE * (denominator - rate), denominator)
        return (
            2 * SCALE
            - 2 * scaled_power_upper(base, n)
            - ceiling(n * rate * scaled_power_upper(base, n - 1), denominator)
        )

    offline = (
        (20 - middle_value) * capped_count_lower(high_rate)
        + middle_value * capped_count_lower(high_rate + middle_rate)
    ) // 20
    offset = n - 2 - Fraction(high_rate, 10) - Fraction(middle_rate * middle_value, 200)
    numerator = offset + Fraction(second, SCALE)
    denominator = offset + Fraction(offline, SCALE)
    assert numerator > 0 and denominator > 0
    return numerator / denominator


def tangent_policy_works(n, ratio):
    # Use integer units of 1/unit so n(1-ratio), n*ratio and (n-1)*ratio
    # are represented exactly, as are all constructed survival sums.
    unit = 10**8 * ratio.denominator
    loss = unit * n * (1 - ratio)
    gain = unit * n * ratio
    anchor = unit * (n - 1) * ratio
    assert loss.denominator == gain.denominator == anchor.denominator == 1
    loss, gain, anchor = int(loss), int(gain), int(anchor)
    survival_sum = 0
    mass = []
    for _ in range(n):
        # The global minimum of r*q**n - (S_i - n*(1-r))*q + S_{i+1}
        # is nonnegative whenever this integer power test holds.
        bound = gain**n * survival_sum**(n - 1)
        factor = anchor**(n - 1)
        lower, upper = 0, gain * n + 1
        while upper - lower > 1:
            trial = (lower + upper) // 2
            if trial**n * factor <= bound:
                lower = trial
            else:
                upper = trial
        assert lower**n * factor <= bound
        new_sum = loss + lower
        mass.append(new_sum - survival_sum)
        survival_sum = new_sum

    mass.reverse()
    assert all(item > 0 for item in mass)
    assert mass[0] >= unit
    assert mass[0] >= mass[1]
    assert all(mass[i + 1] ** 2 >= mass[i] * mass[i + 2] for i in range(n - 2))


def main():
    for k in range(3, 38):
        upper = hard_law(k)
        ratio = Fraction(1 + int(100_000 * upper), 100_000)
        assert upper < ratio
        tangent_policy_works(k + 1, ratio)
    print("Verified tangent policies and hard laws for 3 <= k <= 37.")

    for k in range(38, 5000):
        upper = hard_law(k)
        lower = 1 - (Fraction(1, 8) + Fraction(1, k + 1)) / k
        assert upper < lower, k
    print("Verified the hard laws against the uniform bound for 38 <= k < 5000.")


if __name__ == "__main__":
    main()
