"""Compress dimensions in binary pallet loading while preserving a count threshold."""

from math import gcd

from thin import floor_sum


def _bounded_ratio(a: int, b: int, cutoff: int) -> tuple[int, int]:
    """Return sides whose ratio b/a has the same order against Farey fractions."""
    divisor = gcd(a, b)
    if a // divisor <= cutoff:
        return a // divisor, b // divisor

    lower_num, lower_den = 0, 1
    upper_num, upper_den = 1, 1
    while lower_den + upper_den <= cutoff:
        lower_gap = b * lower_den - a * lower_num
        upper_gap = a * upper_num - b * upper_den
        if lower_gap > upper_gap:
            step = min(
                (cutoff - lower_den) // upper_den, (lower_gap - 1) // upper_gap
            )
            lower_num += step * upper_num
            lower_den += step * upper_den
        else:
            step = min(
                (cutoff - upper_den) // lower_den, (upper_gap - 1) // lower_gap
            )
            upper_num += step * lower_num
            upper_den += step * lower_den
    return lower_den + upper_den, lower_num + upper_num


# A line (slope, offset, denominator) represents (slope * j + offset)/denominator.
_Line = tuple[int, int, int]


def _restrict(
    first: int, last: int, left: _Line, right: _Line
) -> tuple[int, int]:
    """Intersect an integer interval with the inequality left(j) <= right(j)."""
    left_slope, left_offset, left_den = left
    right_slope, right_offset, right_den = right
    slope = left_slope * right_den - right_slope * left_den
    offset = right_offset * left_den - left_offset * right_den
    if slope > 0:
        last = min(last, offset // slope)
    elif slope < 0:
        first = max(first, -(offset // -slope))
    elif offset < 0:
        return 1, 0
    return first, last


def _has_sum(
    dimension: int, a: int, b: int, new_a: int, new_b: int, cutoff: int, target: int
) -> bool:
    """Test for a formerly fitting sum attaining at least target on the new sides."""
    zero = (0, 0, 1)
    target_line = (-new_b, target, new_a)
    cutoff_line = (-1, cutoff, 1)
    dimension_line = (-b, dimension, a)
    for lower, other_lower in ((zero, target_line), (target_line, zero)):
        for upper, other_upper in (
            (cutoff_line, dimension_line), (dimension_line, cutoff_line)
        ):
            first, last = _restrict(0, cutoff, other_lower, lower)
            first, last = _restrict(first, last, upper, other_upper)
            first, last = _restrict(first, last, lower, upper)
            if first > last:
                continue
            count = last - first + 1
            up_slope, up_offset, up_den = upper
            low_slope, low_offset, low_den = lower
            upper_sum = floor_sum(count, up_den, up_slope, up_offset + first * up_slope)
            lower_sum = floor_sum(
                count, low_den, -low_slope, -low_offset - first * low_slope
            )
            if upper_sum + lower_sum + count > 0:
                return True
    return False


def _reduced_dimension(
    dimension: int, a: int, b: int, new_a: int, new_b: int, cutoff: int
) -> int:
    low, high = 0, cutoff * new_a
    while low < high:
        target = (low + high + 1) // 2
        if _has_sum(dimension, a, b, new_a, new_b, cutoff, target):
            low = target
        else:
            high = target - 1
    return low


def normalize_count(
    A: int, B: int, a: int, b: int, n: int
) -> tuple[int, int, int, int, int]:
    """Return an equivalent input with tile sides <= 2n and pallet sides <= 2n²."""
    if min(A, B, a, b, n) <= 0:
        raise ValueError("all inputs must be positive integers")

    a, b = max(a, b), min(a, b)
    new_a, new_b = _bounded_ratio(a, b, n)
    new_A = _reduced_dimension(A, a, b, new_a, new_b, n)
    new_B = _reduced_dimension(B, a, b, new_a, new_b, n)
    if min(new_A, new_B) == 0:
        # No tile fits the original pallet if either dimension is below both sides.
        return 1, 1, 2, 1, n
    return new_A, new_B, new_a, new_b, n
