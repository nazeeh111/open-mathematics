"""Exact counterexample to pointwise monotonicity of balanced odds transport."""

from fractions import Fraction as Q
from math import comb


HORIZON, CAPACITY = 20, 2
LAYER, ESCAPED = Q(1, 2), Q(1, 2)
# Acceptance quantiles in units of 1/10000, by increasing remaining time.
THRESHOLDS = (
    (5000, 5000), (4513, 5000), (0, 4913), (0, 4825), (0, 4740),
    (0, 4656), (0, 4575), (0, 4496), (0, 4419), (0, 4345),
    (0, 4272), (0, 4201), (0, 4132), (0, 4065), (0, 3999),
    (0, 3936), (0, 3874), (0, 3813), (0, 3754), (0, 3697),
    (0, 3641),
)


def original_online():
    value = [Q(0)] * (CAPACITY + 1)
    for _ in range(HORIZON):
        value = [Q(0)] + [
            value[j] + ESCAPED + LAYER * max(0, 1 - value[j] + value[j - 1])
            for j in range(1, CAPACITY + 1)
        ]
    return value[-1]


def transformed_potential(p):
    base = ESCAPED + min(p, LAYER)
    if p >= LAYER:
        return base
    odds_ratio = p * (1 - LAYER) / (LAYER * (1 - p))
    m = HORIZON - CAPACITY
    return base + p * (1 - LAYER) * (1 - odds_ratio**m) / m


def transformed_policy():
    value = [Q(0)] * (CAPACITY + 1)
    for row in THRESHOLDS:
        ps = [Q(units, 10_000) for units in row]
        value = [Q(0)] + [
            (1 - p) * value[j] + p * value[j - 1] + transformed_potential(p)
            for j, p in enumerate(ps, 1)
        ]
    return value[-1]


def main():
    original_prophet = HORIZON * ESCAPED + sum(
        min(CAPACITY, j) * comb(HORIZON, j) * LAYER**j * (1 - LAYER)**(HORIZON - j)
        for j in range(HORIZON + 1)
    )
    mean = ESCAPED + LAYER
    m = HORIZON - CAPACITY
    transformed_prophet = original_prophet + (original_prophet - CAPACITY * mean) / m
    gap = transformed_policy() / transformed_prophet - original_online() / original_prophet
    if gap <= Q(59, 100_000):
        raise ValueError("the rational threshold policy did not certify the claimed gap")
    print("Certified transformed ratio increase greater than 0.00059.")


if __name__ == "__main__":
    main()
