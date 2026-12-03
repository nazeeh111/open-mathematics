"""Reduction to targets far from every disjoint bounded-width XOR.

Integers encode assignments with base bits first, then address bits, then
payload bits in increasing order of address. The learner is a supplied
subroutine for the promised class.
"""
from fractions import Fraction
from math import ceil

from gradient_padding import freeze


def address_value(aux, k):
    index = aux & ((1 << k) - 1)
    return (aux >> (k + index)) & 1


def reduce_learning(oracle, n, leaves, epsilon, learner, rng):
    """learner(lifted_oracle, dimension, leaf_bound, error, rng) returns a Tree."""
    if n < 0 or leaves < 1 or not 0 < epsilon <= 1:
        raise ValueError("invalid dimension, leaf bound or accuracy")
    accuracy = Fraction(epsilon)
    k = (n + leaves + ceil(1 / accuracy) - 1).bit_length()
    m = 1 << k
    base_mask = (1 << n) - 1

    def lifted(point):
        return oracle(point & base_mask) ^ address_value(point >> n, k)

    candidates = []
    for _ in range(4):
        hypothesis = learner(lifted, n+k+m, 2*m*leaves, accuracy/8, rng)
        aux = rng.getrandbits(k+m)
        candidates.append(freeze(hypothesis, n, aux, address_value(aux, k)))

    # Accuracy epsilon/4 simultaneously on four candidates except with
    # probability 1/16 (two-sided Hoeffding and a union bound).
    validation_count = ceil(39 / accuracy**2)
    errors = [0] * len(candidates)
    for _ in range(validation_count):
        point = rng.getrandbits(n)
        truth = oracle(point)
        for i, candidate in enumerate(candidates):
            errors[i] += candidate(point) != truth
    return candidates[min(range(len(errors)), key=errors.__getitem__)]
