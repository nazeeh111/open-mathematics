"""Exact spectral certificates for the eight rows of Wu and Peng, Theorem 1.

Run python3 spectral.py. A Golay row of length n must satisfy |A(z)|² <= 2n
at every point of the unit circle, by expanding the correlation identity.
"""

# Source: https://hexagonmath.org/pdf/2611.01342v1 (mask, offset, sign).
# Each row also specifies the rational points z=(u+iv)/t used for A and B.
CASES = (
    (13744997680842415080923329506062, 87, 1, (3, 4, 5), (33, 56, 65)),
    (45131587558751544818782230567518, 33, 1, (15, 8, 17), (5, 12, 13)),
    (332314219766687667179629462853, 3, -1, (4, 3, 5), (5, 12, 13)),
    (55103358605353619565033847182206, 15, 1, (9, 40, 41), (3, 4, 5)),
)


def norm_squared(row, point):
    """Return a numerator and positive denominator for |sum a_j z^j|²."""
    u, v, t = point
    if u*u + v*v != t*t or t <= 0:
        raise ValueError("expected a rational point on the unit circle")
    x, y, q = 0, 0, 1
    for coefficient in reversed(row):
        x, y, q = u*x - v*y + coefficient*q*t, v*x + u*y, q*t
    return x*x + y*y, q*q


def main():
    for case, (mask, offset, sign, za, zb) in enumerate(CASES, 1):
        a = [1 - 2*((mask >> j) & 1) for j in range(106)]
        b = [0]*106
        for j, value in enumerate(a):
            b[(23*j + offset) % 106] = sign * (-1)**j * value
        for label, row, point in (("A", a, za), ("B", b, zb)):
            p, q = norm_squared(row, point)
            if p <= 2*len(row)*q:
                raise ArithmeticError(f"certificate failed for {label}{case}")
            print(f"{label}{case} at {point}: floor(|P(z)|²) = {p//q}")


if __name__ == "__main__":
    main()
