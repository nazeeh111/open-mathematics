"""Verify full quantile coverage of a rational finite-horizon cutoff policy."""

import argparse
from dataclasses import dataclass
from fractions import Fraction as Q
import json
from math import comb, gcd, lcm
from pathlib import Path


@dataclass(frozen=True)
class CoveragePiece:
    left: Q
    right: Q
    intercept: Q
    slope: Q


@dataclass(frozen=True)
class CoverageResult:
    valid: bool
    violating_q: Q | None
    coverage: Q | None
    benchmark: Q | None
    pieces: tuple[CoveragePiece, ...]


def rational(value):
    if not isinstance(value, (Q, str)) and type(value) is not int:
        raise TypeError("use an integer, Fraction, or rational string")
    return Q(value)


def coverage_pieces(n, k, cutoffs):
    """Return affine pieces from n chronological rows, with slots 1 through k."""
    if type(k) is not int or type(n) is not int or not 1 <= k <= n:
        raise ValueError("require integer horizon n and capacity 1 <= k <= n")
    if len(cutoffs) != n or any(len(row) != k for row in cutoffs):
        raise ValueError("expected n rows of k cutoffs in slot order 1 through k")
    rows = [[rational(cutoff) for cutoff in row] for row in cutoffs]
    if any(not 0 <= cutoff <= 1 for row in rows for cutoff in row):
        raise ValueError("cutoffs must lie in [0, 1]")

    occupancy = [Q(0)] * k + [Q(1)]
    masses = {}
    for row in rows:
        following = [Q(0)] * (k + 1)
        following[0] = occupancy[0]
        for slots, cutoff in enumerate(row, start=1):
            visiting = occupancy[slots]
            selected = visiting * cutoff
            if visiting and cutoff:
                masses[cutoff] = masses.get(cutoff, Q(0)) + visiting
            following[slots] += visiting - selected
            following[slots - 1] += selected
        occupancy = following

    left = intercept = Q(0)
    slope = sum(masses.values(), Q(0))
    pieces = []
    for right in sorted(masses.keys() | {Q(1)}):
        pieces.append(CoveragePiece(left, right, intercept, slope))
        mass = masses.get(right, Q(0))
        intercept += right * mass
        slope -= mass
        left = right
    return tuple(pieces)


def capped_binomial(n, k):
    """Monomial coefficients of B_{n,k}(q), in increasing degree."""
    coefficients = [Q(0)] * (n + 1)
    for hits in range(1, n + 1):
        weight = min(hits, k) * comb(n, hits)
        for j in range(n - hits + 1):
            coefficients[hits + j] += weight * comb(n - hits, j) * (-1)**j
    return coefficients


def evaluate(poly, x):
    value = Q(0)
    for coefficient in reversed(poly):
        value = x * value + coefficient
    return value


def primitive(poly):
    """Scale a nonzero rational polynomial by a positive constant."""
    poly = list(poly)
    while poly and poly[-1] == 0:
        poly.pop()
    if not poly:
        return []
    denominator = lcm(*(value.denominator for value in poly))
    integers = [int(value * denominator) for value in poly]
    divisor = gcd(*integers)
    return [Q(value // divisor) for value in integers]


def negative_remainder(dividend, divisor):
    remainder = list(dividend)
    while len(remainder) >= len(divisor):
        shift = len(remainder) - len(divisor)
        factor = remainder[-1] / divisor[-1]
        for j, value in enumerate(divisor):
            remainder[shift + j] -= factor * value
        while remainder and remainder[-1] == 0:
            remainder.pop()
    return primitive(-value for value in remainder)


def sign_changes(chain, point):
    values = (evaluate(poly, point) for poly in chain)
    signs = [value > 0 for value in values if value]
    return sum(a != b for a, b in zip(signs, signs[1:]))


def sturm_root_count(poly, derivative, left, right):
    """Count distinct roots strictly between two nonroot endpoints."""
    chain = [primitive(poly), primitive(derivative)]
    while remainder := negative_remainder(chain[-2], chain[-1]):
        chain.append(remainder)
    return sign_changes(chain, left) - sign_changes(chain, right)


def convex_violation(poly, left, right):
    """Find a rational negative point, or certify a convex polynomial nonnegative.

    The caller must establish convexity on the interval. Here all inputs are
    affine minus a nonnegative multiple of a concave capped binomial mean.
    """
    left_value, right_value = evaluate(poly, left), evaluate(poly, right)
    if left_value < 0:
        return left
    if right_value < 0:
        return right
    derivative = [i * coefficient for i, coefficient in enumerate(poly) if i]

    # An endpoint zero with the inward derivative of the right sign is safe.
    # With the opposite sign there are negative points immediately inward.
    if left_value == 0:
        if evaluate(derivative, left) >= 0:
            return None
    elif right_value == 0:
        if evaluate(derivative, right) <= 0:
            return None
    else:
        # Positive endpoints enclose a negative value exactly when a convex
        # polynomial has two distinct interior roots. A tangency is safe.
        if evaluate(derivative, left) >= 0 or evaluate(derivative, right) <= 0:
            return None
        if sturm_root_count(poly, derivative, left, right) < 2:
            return None

    # A negative neighborhood is now known to exist. Bisection with the
    # derivative keeps a minimizer in the bracket until a negative point is hit.
    while True:
        midpoint = (left + right) / 2
        if evaluate(poly, midpoint) < 0:
            return midpoint
        slope = evaluate(derivative, midpoint)
        if slope < 0:
            left = midpoint
        elif slope > 0:
            right = midpoint
        else:
            raise ArithmeticError("an established negative minimum was missed")


def check_policy(n, k, cutoffs, ratio):
    """Check A(q) >= ratio * B(q) for the entire unit interval."""
    ratio = rational(ratio)
    if not 0 <= ratio <= 1:
        raise ValueError("ratio must lie in [0, 1]")
    pieces = coverage_pieces(n, k, cutoffs)
    benchmark = capped_binomial(n, k)
    for piece in pieces:
        slack = [-ratio * coefficient for coefficient in benchmark]
        slack[0] += piece.intercept
        slack[1] += piece.slope
        q = convex_violation(slack, piece.left, piece.right)
        if q is not None:
            coverage = piece.intercept + q * piece.slope
            denominator = evaluate(benchmark, q)
            if not 0 < q <= 1 or not coverage < ratio * denominator:
                raise ArithmeticError("invalid violating quantile")
            return CoverageResult(False, q, coverage, denominator, pieces)
    return CoverageResult(True, None, None, None, pieces)


def self_test():
    # With a=1/5, the target 4/5 is attained at the interior tangent q=1/2.
    rows = [["1/5"], [1]]
    exact = check_policy(2, 1, rows, "4/5")
    assert exact.valid and len(exact.pieces) == 2
    piece = exact.pieces[-1]
    assert piece.intercept + piece.slope / 2 == Q(4, 5) * evaluate(
        capped_binomial(2, 1), Q(1, 2)
    )
    assert check_policy(2, 2, [[1, 1], [1, 1]], 1).valid

    interior = check_policy(2, 1, rows, Q(4, 5) + Q(1, 10**20))
    assert not interior.valid and Q(1, 5) < interior.violating_q < 1
    near_zero = check_policy(2, 1, [["9/10"], [1]], Q(11, 20) + Q(1, 10**25))
    assert not near_zero.valid and 0 < near_zero.violating_q < Q(1, 10**23)
    assert check_policy(2, 1, [["9/10"], [1]], Q(11, 20)).valid
    assert check_policy(1, 1, [[0]], 1).violating_q == 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("policy", type=Path, nargs="?",
                        help="JSON object with n, k, cutoffs, and ratio")
    args = parser.parse_args()
    if args.policy is None:
        if not __debug__:
            raise SystemExit("Run the self-test without Python optimization (-O).")
        self_test()
        print("Exact cutoff checks passed, including tangency and a near-zero violation.")
        return

    data = json.loads(args.policy.read_text())
    result = check_policy(data["n"], data["k"], data["cutoffs"], data["ratio"])
    if result.valid:
        print(f"Coverage certified on all {len(result.pieces)} pieces.")
    else:
        q = result.violating_q
        print(f"Coverage fails at q={q}, with A={result.coverage} and B={result.benchmark}.")
        raise SystemExit(1)


if __name__ == "__main__":
    main()
