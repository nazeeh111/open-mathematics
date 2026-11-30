"""Count the invertible palindromic folds by inclusion-exclusion over F₂ factors."""
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from golay_support import product, remainder


def irreducibles(modulus):
    remaining = modulus
    out = []
    # Roots have orders dividing 65, so 2^12=1 modulo their orders.
    assert (2**12 - 1) % 65 == 0
    for degree in range(1, 13):
        for factor in range((1 << degree) + 1, 1 << (degree + 1), 2):
            if remainder(remaining, factor) == 0:
                # Divide by the discovered monic factor longhand.
                out.append(factor)
                q = 0
                while remaining:
                    shift = remaining.bit_length() - factor.bit_length()
                    if shift < 0:
                        raise ArithmeticError("nonzero polynomial remainder")
                    q |= 1 << shift
                    remaining ^= factor << shift
                remaining = q
    assert remaining == 1
    return out


def divisible_folds(modulus):
    pivots = {}
    for j in range(32):
        col = remainder((1 << j) ^ (1 << (64-j)), modulus)
        while col:
            lead = col.bit_length()-1
            if lead not in pivots:
                pivots[lead] = col
                break
            col ^= pivots[lead]
    target = remainder(1 << 32, modulus)
    while target:
        lead = target.bit_length()-1
        if lead not in pivots:
            return 0
        target ^= pivots[lead]
    return 1 << (32-len(pivots))


def main():
    factors = irreducibles((1 << 65) | 1)
    assert len(factors) == 7
    units = 0
    for k in range(len(factors)+1):
        for group in combinations(factors,k):
            m = 1
            for g in group:
                m = product(m,g)
            units += (-1)**k * divisible_folds(m)
    assert units == 3*63**5
    print("irreducibles", *(hex(g) for g in factors))
    print("unit", units, "nonunit", (1<<32)-units, "skipped", (units-1)//2)


if __name__ == "__main__":
    main()
