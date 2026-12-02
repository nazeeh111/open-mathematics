"""Replay rational lower and upper certificates for the finite word game."""

import json
import sys
from fractions import Fraction
from itertools import combinations
from math import comb
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from separation import WordGame, nonnegative_slack  # noqa: E402


def rejection_times(word, n):
    return tuple(index for index in range(n) if index not in word)


def cut_line(word, comparator, n, k):
    high = sum(i < j for i, j in zip(word, comparator))
    low = sum(
        i < j for i, j in zip(rejection_times(word, n), rejection_times(comparator, n))
    )
    return high, k - high + low


def capped_count(n, k, q):
    return sum(
        min(j, k) * comb(n, j) * q**j * (1 - q) ** (n - j)
        for j in range(1, n + 1)
    )


def upper_bound(n, k, layers):
    """Return the largest average normalized payoff over the complete words.

    Each layer is a triple of comparator word, positive rational quantile,
    and rational mixture weight. Maximizing over complete words suffices
    because any strategy in the word-game formula is a probability mixture.
    """
    layers = tuple(layers)
    words = tuple(combinations(range(n), k))
    assert 1 <= k < n and sum(weight for _, _, weight in layers) == 1
    coefficients = []
    for comparator, q, weight in layers:
        assert comparator in words and isinstance(q, Fraction) and 0 < q <= 1
        assert isinstance(weight, Fraction) and weight > 0
        coefficients.append((comparator, q, weight / capped_count(n, k, q)))

    def payoff(word):
        total = Fraction(0)
        for comparator, q, multiplier in coefficients:
            intercept, slope = cut_line(word, comparator, n, k)
            total += multiplier * (intercept + q * slope)
        return total

    return max(map(payoff, words))


def lower_certificate(n, k, weights, ratio):
    game = WordGame(n, k, weights)
    for comparator in combinations(range(n), k):
        intercept = Fraction(0)
        slope = Fraction(0)
        for word, weight in weights.items():
            h, c = cut_line(word, comparator, n, k)
            intercept += weight * h
            slope += weight * c
        assert nonnegative_slack((intercept, slope), game.benchmark, ratio), comparator
    assert game.guarantees(ratio)


ENDPOINTS = {
    5: ("0.891845", "0.891851"),
    6: ("0.882855907", "0.8828582"),
    7: ("0.876084159", "0.876090"),
}


def main():
    if not __debug__:
        raise SystemExit("Run this verifier without Python optimization (-O).")
    certificate = json.loads(Path(__file__).with_name("certificates.json").read_text())
    scale = certificate["weight_scale"]
    assert isinstance(scale, int) and scale > 0
    for n, (lower, upper) in ENDPOINTS.items():
        data = certificate["horizons"][str(n)]
        weights = {tuple(word): Fraction(weight, scale) for word, weight in data["lower_weights"]}
        assert len(weights) == len(data["lower_weights"])
        lower_certificate(n, 2, weights, Fraction(lower))
        layers = [
            (tuple(comparator), Fraction(q), Fraction(weight, scale))
            for comparator, q, weight in data["upper_layers"]
        ]
        bound = upper_bound(n, 2, layers)
        assert bound < Fraction(upper), bound
        print(f"{lower} <= val(2,{n}) < {upper}")
    for shorter, longer in ((5, 6), (6, 7)):
        assert Fraction(ENDPOINTS[longer][1]) < Fraction(ENDPOINTS[shorter][0])


if __name__ == "__main__":
    main()
