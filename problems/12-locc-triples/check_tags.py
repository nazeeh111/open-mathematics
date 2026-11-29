"""Verify the explicit product-tag certificate using exact rational arithmetic."""

from fractions import Fraction as Q


def gram_entry(left, right):
    """Coordinates are scalar, sqrt(3) times X, and sqrt(3) times Z."""
    return left[0] * right[0] + 3 * sum(
        left[index] * right[index] for index in (1, 2)
    )


def check_coherent_exclusion():
    """Check both Bob block triangles in coordinates (x, y / sqrt(3))."""
    def rotated(real, imag_scaled):
        # A diagonal amplitude with argument delta gives exp(-2 i delta).
        modulus_squared = real**2 + 3 * imag_scaled**2
        return ((real**2 - 3 * imag_scaled**2) / modulus_squared,
                -2 * real * imag_scaled / modulus_squared)

    def det(v, w):
        return v[0] * w[1] - v[1] * w[0]

    identity = (Q(1), Q(0))
    b = rotated(Q(1, 2), Q(1, 2))
    c = rotated(-Q(1, 2), Q(12, 25))
    d = rotated(-Q(1, 2), Q(1, 2))
    for last in (c, d):
        points = (identity, b, last)
        assert all(x*x + 3*y*y == 1 for x, y in points)
        cofactors = (det(b, last), det(last, identity), det(identity, b))
        weights = tuple(value / sum(cofactors) for value in cofactors)
        assert all(weight > 0 for weight in weights) and sum(weights) == 1
        for coordinate in (0, 1):
            assert sum(w * v[coordinate] for w, v in zip(weights, points)) == 0


def main():
    assert Q(7, 25) ** 2 + Q(24, 25) ** 2 == 1
    tags = (
        (Q(1), Q(0), Q(0)),
        (Q(1, 2), Q(0), Q(1, 2)),
        (-Q(1, 2), Q(7, 50), Q(24, 50)),
    )
    gram = tuple(tuple(gram_entry(left, right) for right in tags) for left in tags)
    assert gram == (
        (Q(1), Q(1, 2), -Q(1, 2)),
        (Q(1, 2), Q(1), Q(47, 100)),
        (-Q(1, 2), Q(47, 100), Q(1)),
    )
    assert gram[0][1] * gram[0][2] * gram[1][2] < 0

    weights = (Q(47, 147), Q(50, 147), Q(50, 147))
    assert sum(weights) == 1 and all(weight > 0 for weight in weights)
    # Use the unnormalized direction n1 + n2 in the Gram coordinates.
    direction_coefficients = (0, 1, 1)
    dots = tuple(
        sum(entry * coefficient for entry, coefficient in zip(row, direction_coefficients))
        for row in gram
    )
    assert dots[1] + dots[2] > 0
    assert tuple(weight * dot for weight, dot in zip(weights, dots)) == (
        Q(0),
        Q(1, 2),
        Q(1, 2),
    )

    # The commuting angles have sine and cosine squares 3/4 and 1/4.
    base_gap_squared = min(Q(3, 4), Q(1, 4))
    perturbation_norm_squared = Q(3, 4) * (Q(7, 25) ** 2 + Q(1, 25) ** 2)
    assert perturbation_norm_squared == Q(3, 50)
    assert 2 * perturbation_norm_squared == Q(3, 25) < base_gap_squared
    print("Verified the exact tag Gram, exclusion direction, and overlap gap.")


if __name__ == "__main__":
    main()
    check_coherent_exclusion()
    print("Verified both equatorial exclusion triangles for the non-product triple.")
