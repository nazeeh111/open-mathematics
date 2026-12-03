"""Replay the exact three-draw certificate with Python's standard library."""

from fractions import Fraction


A = Fraction(63, 100)
B = Fraction(8, 25)
RATIO = Fraction(583, 625)
SUBINTERVALS = 32


def bernstein_coefficients(
    left: Fraction, right: Fraction, slope: Fraction, intercept: Fraction
) -> tuple[Fraction, ...]:
    """Cubic Bernstein coefficients of RATIO*x^3 + slope*x + intercept."""
    width = right - left
    value_left = RATIO * left**3 + slope * left + intercept
    value_right = RATIO * right**3 + slope * right + intercept
    derivative_left = 3 * RATIO * left**2 + slope
    derivative_right = 3 * RATIO * right**2 + slope
    return (
        value_left,
        value_left + width * derivative_left / 3,
        value_right - width * derivative_right / 3,
        value_right,
    )


def main() -> None:
    base_slope = 2 - A - A * B - 3 * RATIO
    pieces = (
        (Fraction(0), B, base_slope + 1 + A, Fraction(0)),
        (B, A, base_slope + 1, A * B),
        (A, Fraction(1), base_slope, A + A * B),
    )
    assert 0 < B < A < 1
    assert 0 < RATIO < 1
    for left, right, slope, intercept in pieces:
        width = (right - left) / SUBINTERVALS
        minimum = min(
            coefficient
            for index in range(SUBINTERVALS)
            for coefficient in bernstein_coefficients(
                left + index * width, left + (index + 1) * width, slope, intercept
            )
        )
        assert minimum >= 0
        print(f"[{left}, {right}] minimum coefficient = {minimum}")
    print(f"Three-draw universal lower bound = {RATIO}")


if __name__ == "__main__":
    main()
