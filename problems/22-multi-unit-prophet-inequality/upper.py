"""Exactly verify an upper bound for the two-choice, four-draw i.i.d. ratio."""

from decimal import Decimal, localcontext
from fractions import Fraction
from itertools import product
from math import prod


EPSILON = Fraction(1, 10**8)
SUPPORT = (
    Fraction(0),
    Fraction("0.447136"),
    Fraction("0.666389"),
    Fraction(1),
    Fraction("0.201004") / EPSILON,
)
PROBABILITIES = tuple(
    (1 - EPSILON) * Fraction(weight)
    for weight in ("0.321655", "0.093525", "0.311961", "0.272859")
) + (EPSILON,)


def decimal(value):
    with localcontext() as context:
        context.prec = 30
        return Decimal(value.numerator) / Decimal(value.denominator)


def main():
    assert sum(PROBABILITIES) == 1
    assert all(p > 0 for p in PROBABILITIES)
    assert 0 <= SUPPORT[0] and all(a < b for a, b in zip(SUPPORT, SUPPORT[1:]))

    bellman = [(Fraction(0),) * 3]
    for _ in range(4):
        previous = bellman[-1]
        bellman.append(
            (Fraction(0),)
            + tuple(
                sum(
                    probability * max(previous[k], value + previous[k - 1])
                    for value, probability in zip(SUPPORT, PROBABILITIES)
                )
                for k in (1, 2)
            )
        )

    online = offline = policy = total_probability = Fraction(0)
    online = bellman[4][2]
    for outcome in product(range(len(SUPPORT)), repeat=4):
        probability = prod(PROBABILITIES[i] for i in outcome)
        total_probability += probability
        draws = tuple(SUPPORT[i] for i in outcome)
        offline += probability * sum(sorted(draws)[-2:])

        choices = 2
        reward = Fraction(0)
        for remaining, value in zip(range(3, -1, -1), draws):
            continuation = bellman[remaining]
            if choices and value + continuation[choices - 1] >= continuation[choices]:
                reward += value
                choices -= 1
        policy += probability * reward

    assert total_probability == 1
    assert policy == online
    assert offline > 0
    ratio = online / offline
    assert Fraction("0.908155") < ratio < Fraction("0.908156")
    for label, value in (("online", online), ("offline", offline), ("ratio", ratio)):
        print(f"{label} = {value} = {decimal(value)}")


if __name__ == "__main__":
    main()
