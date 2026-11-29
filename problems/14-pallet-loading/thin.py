"""Exact binary-input decision algorithm for min(A, B) < a + b."""


def floor_sum(count: int, modulus: int, slope: int, offset: int) -> int:
    """Sum floor((slope * i + offset) / modulus) for 0 <= i < count."""
    total = 0
    while True:
        quotient, slope = divmod(slope, modulus)
        total += quotient * count * (count - 1) // 2
        quotient, offset = divmod(offset, modulus)
        total += quotient * count
        last = slope * count + offset
        if last < modulus:
            return total
        count, offset = divmod(last, modulus)
        modulus, slope = slope, modulus


def thin_feasible(A: int, B: int, a: int, b: int, n: int) -> bool:
    """Decide whether the thin pallet fits at least n boxes."""
    if min(A, B, a, b, n) <= 0:
        raise ValueError("all inputs must be positive integers")
    A, B = max(A, B), min(A, B)
    if B >= a + b:
        raise ValueError("requires min(A, B) < a + b")

    # Use p columns of width a and q columns of width b.
    u, v = B // b, B // a
    maximum_p = A // a
    if u * maximum_p >= n:
        return True
    if v == 0:
        return False

    # The pure-p test ensures (n-u*p)/v stays positive.
    # A real q interval exists exactly when (a*v-b*u)*p <= A*v-b*n.
    slope = a * v - b * u
    offset = A * v - b * n
    first, last = 0, maximum_p
    if slope > 0:
        last = min(last, offset // slope)
    elif slope < 0:
        first = max(first, -(offset // -slope))
    elif offset < 0:
        return False
    if first > last:
        return False

    # On this interval the integer q count is nonnegative, even if zero.
    count = last - first + 1
    upper = floor_sum(count, b, -a, A - a * first)
    negated_lower = floor_sum(count, v, u, u * first - n)
    return upper + negated_lower + count > 0
