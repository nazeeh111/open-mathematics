#!/usr/bin/env python3
"""Check the shear and Hall–Witt equations for the F16 control."""

from itertools import product


# Encode F2[t]/(t^4 + t + 1) in the polynomial basis, low bit first.
BASIS = (1, 2, 4, 8)
MODULUS = 0b10011


def multiply(left, right):
    result = 0
    while right:
        if right & 1:
            result ^= left
        right >>= 1
        left <<= 1
        if left & 0b10000:
            left ^= MODULUS
    return result


def square(value):
    return multiply(value, value)


def eighth_power(value):
    return square(square(square(value)))


def beta(x, y):
    return multiply(x, square(y)) ^ multiply(square(x), y)


def gamma_row(w, y):
    """Coefficients of gamma(w, y), after the four delta coefficients."""
    row = 0
    for i, first in enumerate(BASIS):
        for j, second in enumerate(BASIS):
            if w & first and y & second:
                row |= 1 << (4 + 4 * i + j)
    return row


def rank(rows):
    pivots = {}
    for row in rows:
        while row:
            leading = row.bit_length() - 1
            if leading not in pivots:
                pivots[leading] = row
                break
            row ^= pivots[leading]
    return len(pivots)


def main():
    # Each equation is F2-trilinear, so basis triples give all constraints.
    shear_rows = [
        multiply(a, beta(x, y))
        ^ gamma_row(multiply(a, eighth_power(x)), y)
        ^ gamma_row(multiply(a, eighth_power(y)), x)
        for a, x, y in product(BASIS, repeat=3)
    ]
    hall_witt_rows = [
        gamma_row(beta(x, y), z)
        ^ gamma_row(beta(y, z), x)
        ^ gamma_row(beta(z, x), y)
        for x, y, z in product(BASIS, repeat=3)
    ]
    ranks = rank(shear_rows), rank(shear_rows + hall_witt_rows)
    if ranks != (16, 20):
        raise SystemExit(f"Unexpected ranks: {ranks}")
    print(f"Shear rank: {ranks[0]}/20. With Hall–Witt: {ranks[1]}/20.")


if __name__ == "__main__":
    main()
