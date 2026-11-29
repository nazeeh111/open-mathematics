"""Finite boundary checks for the product caps and exact far-only reads."""

from itertools import combinations_with_replacement, product


def cap_offsets(width, blocks):
    base, remainder = divmod(width, blocks)
    lengths = [base + (i < remainder) for i in range(blocks)]
    kept = []
    for address in range(1 << width):
        offset = 0
        for length in lengths:
            mask = (1 << length) - 1
            distance = ((address >> offset) & mask).bit_count()
            score = length - 2 * distance
            if score <= 0 or 2 * score**2 <= length:
                break
            offset += length
        else:
            kept.append(address)
    return kept


def check_caps():
    for width in range(1, 11):
        for blocks in range(1, width + 1):
            members = cap_offsets(width, blocks)
            assert len(members) * 24**blocks >= 2**width
            for a in members:
                for b in members:
                    agreements = width - (a ^ b).bit_count()
                    assert 4 * agreements**2 > blocks * width


def check_repeated_addresses():
    # Tolerance 1/3, width 3: distance 2 is readable, distance 1 is not.
    # Enumerate one-bit hints on three-bit databases and test distinguishability.
    databases = list(product(range(2), repeat=3))
    feasible = 0
    for addresses in combinations_with_replacement(range(8), 3):
        far = [[j for j in range(3) if (a ^ addresses[j]).bit_count() >= 2]
               for a in addresses]
        conflicts = []
        for j, x in enumerate(databases):
            for k, y in enumerate(databases[:j]):
                if any(x[i] != y[i] and all(x[t] == y[t] for t in far[i])
                       for i in range(3)):
                    conflicts.append((j, k))
        has_hint = any(all(((hint >> j) ^ (hint >> k)) & 1 for j, k in conflicts)
                       for hint in range(256))
        has_unreadable_pair = any(j not in far[i] for i in range(3) for j in range(i))
        # When every pair is readable, total parity is a one-bit hint.
        assert has_hint == (not has_unreadable_pair)
        feasible += has_hint
    assert feasible > 0
    return feasible


if __name__ == "__main__":
    check_caps()
    count = check_repeated_addresses()
    print(f"55 product caps checked; {count} of 120 address multisets admit a one-bit hint.")
