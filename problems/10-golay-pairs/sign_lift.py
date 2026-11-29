"""Exact sign lifting on disjoint supports of two ternary rows.

Run python3 sign_lift.py for the exhaustive small-support regression.
"""
from itertools import product


def solve(n, U, V, max_dimension=20):
    """Find signs with zero combined aperiodic autocorrelation at every k>0.

    Return status, dimension after symmetry normalization and parity constraints,
    and signed rows for a witness. Unknown means the dimension limit was exceeded.
    """
    if n < 1 or max_dimension < 0:
        raise ValueError("expected positive length and nonnegative dimension limit")
    supports = [tuple(sorted(set(s))) for s in (U, V)]
    if set(supports[0]).intersection(supports[1]):
        raise ValueError("supports overlap")
    if any(j < 0 or j >= n for s in supports for j in s):
        raise ValueError("index outside row")
    occupied = sorted(supports[0] + supports[1])
    masks = [sum(1 << j for j in s) for s in supports]
    basis = {}

    def add(mask, rhs):
        while mask:
            pivot = mask.bit_length() - 1
            if pivot not in basis:
                basis[pivot] = (mask, rhs)
                return True
            leader, value = basis[pivot]
            mask ^= leader
            rhs ^= value
        return rhs == 0

    def result(status, dimension=None, rows=None):
        return dict(status=status, dimension=dimension, rows=rows)

    # Each row may be negated independently. Simultaneous alternating
    # negation further flips the relative signs of opposite-parity positions.
    alt_pinned = False
    for s in supports:
        if s:
            add(1 << s[0], 0)
            if not alt_pinned:
                opposite = next((j for j in s if (j-s[0]) % 2), None)
                if opposite is not None:
                    add(1 << opposite, 0)
                    alt_pinned = True

    lags = []
    for k in range(1, n):
        starts = (masks[0] & (masks[0] >> k)) | (masks[1] & (masks[1] >> k))
        count = starts.bit_count()
        # Exactly half the products must be negative. Each endpoint bit
        # contributes its variable to the parity of the negative count.
        if count % 2 or not add(starts ^ (starts << k), count // 2 % 2):
            return result("unsat")
        if count:
            lags.append((k, starts, count // 2))

    free = [j for j in occupied if j not in basis]
    dim = len(free)
    if dim > max_dimension:
        return result("unknown", dim)

    def extend(bits, homogeneous):
        for p in sorted(basis):
            row, rhs = basis[p]
            parity = (row & bits).bit_count() % 2
            if parity ^ (0 if homogeneous else rhs):
                bits |= 1 << p
        return bits

    bits = extend(0, False)
    generators = [extend(1 << j, True) for j in free]
    for idx in range(1 << dim):
        if idx:
            bits ^= generators[(idx & -idx).bit_length() - 1]
        if all(((bits ^ (bits >> k)) & starts).bit_count() == half
               for k, starts, half in lags):
            rows = [[0 if not ((m >> j) & 1) else 1-2*((bits >> j) & 1)
                     for j in range(n)] for m in masks]
            return result("sat", dim, rows)
    return result("unsat", dim)


def valid(rows):
    n = len(rows[0])
    return all(sum(row[j]*row[j+k] for row in rows for j in range(n-k)) == 0
               for k in range(1, n))


def self_test():
    cases = 0
    for n in range(1, 7):
        for labels in product(range(3), repeat=n):
            U, V = ([j for j in range(n) if labels[j] == t] for t in (1, 2))
            positions = U + V
            exists = False
            for signs in product((-1, 1), repeat=len(positions)):
                rows = [[0]*n for _ in range(2)]
                for j, sign in zip(positions, signs):
                    rows[labels[j]-1][j] = sign
                if valid(rows):
                    exists = True
                    break
            outcome = solve(n, U, V)
            assert outcome["status"] == ("sat" if exists else "unsat")
            if exists:
                assert valid(outcome["rows"])
                for row, support in zip(outcome["rows"], (U, V)):
                    assert all(abs(v) == int(j in support) for j, v in enumerate(row))
            cases += 1
    print(f"{cases} ordered disjoint-support cases agree with direct enumeration")


if __name__ == "__main__":
    self_test()
