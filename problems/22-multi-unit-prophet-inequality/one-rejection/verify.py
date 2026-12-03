"""Certify a bracket for the optimal worst-case ratio with two choices in three draws."""

from fractions import Fraction as Q
from math import comb


if not __debug__:
    raise RuntimeError("Run this verifier with Python assertions enabled.")
LOWER = Q("0.9336531698")
UPPER = Q("0.9336531699")


def bernstein_coefficients(power, x0, y0, side):
    """Convert a sparse bivariate power polynomial to degree-(3,3) Bernstein form."""
    local = [[Q(0) for _ in range(4)] for _ in range(4)]
    for (i, j), coefficient in power.items():
        for a in range(i + 1):
            for b in range(j + 1):
                local[a][b] += (
                    coefficient * comb(i, a) * comb(j, b)
                    * x0 ** (i - a) * y0 ** (j - b) * side ** (a + b)
                )
    for i in range(4):
        for j in range(4):
            yield sum(
                local[a][b] * Q(comb(i, a), comb(3, a)) * Q(comb(j, b), comb(3, b))
                for a in range(i + 1)
                for b in range(j + 1)
            )


def certify_lower():
    # Numerator minus LOWER times denominator, as a polynomial in p and q.
    polynomial = {
        (0, 0): 3 * (1 - LOWER),
        (1, 0): -3 * (1 - LOWER),
        (0, 1): 3 * (1 - LOWER),
        (1, 1): -1,
        (3, 1): LOWER,
        (0, 3): LOWER,
        (1, 3): -LOWER,
    }
    boxes = [(Q(0), Q(0), Q(1), 0)]
    certified = 0
    while boxes:
        x, y, side, depth = boxes.pop()
        if min(bernstein_coefficients(polynomial, x, y, side)) >= 0:
            certified += 1
            continue
        assert depth < 24, (x, y, side)
        half = side / 2
        boxes.extend(
            (x + dx, y + dy, half, depth + 1)
            for dx in (0, half)
            for dy in (0, half)
        )
    return certified


def certify_upper():
    p, q = Q("0.76277870"), Q("0.47414221")
    epsilon = Q("0.000001")
    threshold = q / (1 - p + q)
    high = 1 + (1 - threshold) / epsilon
    atoms = [(0, 1 - p), (threshold, p - q), (1, q - epsilon), (high, epsilon)]
    assert all(mass > 0 for _, mass in atoms)
    assert sum(mass for _, mass in atoms) == 1
    assert sum(value * mass for value, mass in atoms) == 1
    online_min = Q(1)
    for _ in range(2):
        online_min = sum(min(value, online_min) * mass for value, mass in atoms)
    offline_min = threshold * p**3 + (1 - threshold) * q**3 + (high - 1) * epsilon**3
    assert (3 - online_min) / (3 - offline_min) < UPPER


if __name__ == "__main__":
    print(f"Lower endpoint certified across {certify_lower()} dyadic boxes.")
    certify_upper()
    print("Upper endpoint certified on an explicit four-atom law.")
