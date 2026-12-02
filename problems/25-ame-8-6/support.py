"""Exact necessary active-symbol profiles for one six-coordinate slice."""
from itertools import combinations, combinations_with_replacement


def profiles(k):
    # k is the total residual weight, with pair-cell capacity scaled to one.
    heavy = 36 - k
    for sizes in combinations_with_replacement(range(1, min(6, k // 2) + 1), 6):
        pairs = list(combinations(sizes, 2))
        if any(a * b < k for a, b in pairs):
            continue
        hits = 6 * sum(sizes) - 6 * k
        overlaps = sum(a * b - k for a, b in pairs)
        if hits < 0 or hits > 6 * heavy:
            continue
        q, r = divmod(hits, heavy)
        least = heavy * q * (q - 1) // 2 + r * q
        if least <= overlaps:
            yield sizes


if __name__ == "__main__":
    for deficit in range(1, 9):
        print(deficit, list(profiles(deficit)))
    assert all(not list(profiles(k)) for k in range(1, 8))
    print("Preliminary profile-only support bound:", 36 * (36 + 8))
