"""Exact finite checks for the same-law single-unit adjacent comparison."""

from fractions import Fraction


SCALE = 10**18
BRACKET_STEP = 10**7


def approximate_terminal(n, a):
    value = 0.0
    for _ in range(n):
        value = ((a + n * value ** (n - 1)) / (n - 1)) ** (1 / n)
    return value


def approximate_parameter(n):
    low, high = 0.0, 1.0
    for _ in range(50):
        middle = (low + high) / 2
        if approximate_terminal(n, middle) < 1:
            low = middle
        else:
            high = middle
    return round((low + high) * SCALE / 2)


def floor_root(value, degree):
    """Floor of the integer degree-th root, by monotone integer search."""
    low = 0
    high = 1 << ((value.bit_length() + degree - 1) // degree)
    while high - low > 1:
        middle = (low + high) // 2
        if middle**degree <= value:
            low = middle
        else:
            high = middle
    return low


def enclosed_orbit(n, a_low, a_high):
    """Enclose t_i(a) for all a in [a_low/SCALE, a_high/SCALE]."""
    scale_power = SCALE ** (n - 1)
    lower = upper = 0
    orbit = [(lower, upper)]
    for _ in range(n):
        low_power = a_low * scale_power + n * SCALE * lower ** (n - 1)
        high_power = a_high * scale_power + n * SCALE * upper ** (n - 1)
        lower = floor_root(low_power // (n - 1), n)
        upper = floor_root(high_power // (n - 1), n) + 1
        orbit.append((lower, upper))
    return orbit


def finite_comparison(n):
    approximation = approximate_parameter(n)
    a_low, a_high = approximation - BRACKET_STEP, approximation + BRACKET_STEP
    assert 0 < a_low < a_high
    assert enclosed_orbit(n, a_low, a_low)[-1][1] < SCALE
    assert enclosed_orbit(n, a_high, a_high)[-1][0] > SCALE

    term_sum = Fraction(0)
    g_lower = g_upper = Fraction(1)
    for low, high in enclosed_orbit(n, a_low, a_high)[1:-1]:
        lower, upper = Fraction(low, SCALE), Fraction(high, SCALE)
        assert 0 < lower <= upper < 1
        term_sum += g_lower * (1 - upper) * lower**n
        g_lower *= lower
        g_upper *= upper
    assert term_sum > Fraction(a_high, SCALE) * g_upper, n


def main():
    if not __debug__:
        raise SystemExit("Run without Python optimization (-O).")
    for n in range(2, 100):
        finite_comparison(n)
    # Round 1/3 upward for the test. Terminal t_n increases in a.
    one_third_upper = (SCALE + 2) // 3
    assert enclosed_orbit(100, one_third_upper, one_third_upper)[-1][1] < SCALE
    print("Strict same-law comparisons verified for 2 <= n < 100.")
    print("The recurrence parameter at n = 100 exceeds 1/3.")


if __name__ == "__main__":
    main()
