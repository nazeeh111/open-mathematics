"""Exact beta-transport checks for two choices from three to four draws."""

from fractions import Fraction as Q
from math import isqrt
from pathlib import Path
from runpy import run_path


CELLS = 256
SQRT_SCALE = 10**20


def square_root_upper(value):
    scaled_numerator = value.numerator * SQRT_SCALE**2
    integer_root = isqrt(scaled_numerator // value.denominator)
    if integer_root**2 * value.denominator < scaled_numerator:
        integer_root += 1
    return Q(integer_root, SQRT_SCALE)


def optimizer_online_bounds():
    root = Path(__file__).resolve().parents[2]
    reference = run_path(str(root / "one-rejection" / "transfer" / "verify.py"))
    scale = reference["SCALE"]
    low, high = reference["ratio_bracket"](3)
    layers, widths, _ = reference["body"](3, low, high)
    mean_lower = sum(Q(layer.low * width.low, scale**2)
                     for layer, width in zip(layers, widths))
    escape_upper = 1 - mean_lower
    short_lower = 3 - Q(layers[0].high * widths[0].high, scale**2)

    upper_layers = [Q(layer.high, scale) for layer in layers]
    upper_widths = [Q(width.high, scale) for width in widths]
    grid = [Q(i, CELLS) for i in range(CELLS + 1)]
    upper_potentials = []
    for right in grid[1:]:
        quantile_upper = min(Q(1), right * square_root_upper(3 - 2 * right))
        body_upper = sum(width * min(quantile_upper, layer)
                         for width, layer in zip(upper_widths, upper_layers))
        upper_potentials.append(Q(3, 4) * (escape_upper + body_upper))

    values = [Q(0)] * 3
    for _ in range(4):
        previous = values
        values = [Q(0)]
        for slots in (1, 2):
            values.append(max(
                potential + max(
                    (1 - left) * previous[slots] + left * previous[slots - 1],
                    (1 - right) * previous[slots] + right * previous[slots - 1],
                )
                for left, right, potential in zip(grid, grid[1:], upper_potentials)
            ))
    return short_lower, values[2]


def ordinary_witness():
    p_star = Q(1119, 800000000)
    p_zero = Q(97, 625)
    root_star, root_zero = Q(34641, 20000), Q(41, 25)
    assert root_star**2 == 3 - 2 * p_star
    assert root_zero**2 == 3 - 2 * p_zero
    epsilon = p_star * root_star
    assert epsilon == Q(38763279, 16000000000000)
    assert 0 < epsilon < Q(3, 4)
    assert p_zero * root_zero >= Q(1, 4) + epsilon

    short = [Q(0)] * 3
    for _ in range(3):
        prior = short
        short = [Q(0)] + [
            prior[j] + Q(3, 4) + Q(1, 4) * max(0, 1 - prior[j] + prior[j - 1])
            for j in (1, 2)
        ]
    assert short[2] == Q(47, 16)

    chosen = [(Q(1), Q(1)), (p_zero, Q(1)), (p_star, p_zero), (p_star, p_zero)]
    long = [Q(0)] * 3
    for thresholds in chosen:
        prior = long
        long = [Q(0)] + [
            (1 - p) * prior[j] + p * prior[j - 1] + (
                Q(9, 16) if p == p_star else Q(3, 4)
            )
            for j, p in enumerate(thresholds, start=1)
        ]
    assert long[2] == Q(3671966088869763, 1250000000000000)
    assert long[2] > short[2]


def main():
    if not __debug__:
        raise SystemExit("Run without Python optimization (-O).")
    short_lower, long_upper = optimizer_online_bounds()
    assert short_lower > Q(2491, 1000)
    assert long_upper < Q(246, 100)
    assert short_lower - long_upper > Q(3, 100)
    ordinary_witness()
    print("The unique compact optimizer's transported online reward drops by over 0.03.")
    print("The ordinary rational counterexample raises the online reward.")


if __name__ == "__main__":
    main()
