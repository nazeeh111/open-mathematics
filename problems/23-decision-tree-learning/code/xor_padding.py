"""Reduction to targets far from every disjoint bounded-width XOR.

Integers encode assignments with base bits first, then address bits, then
payload bits in increasing order of address. The learner is a supplied
subroutine for the promised class.
"""
from fractions import Fraction
from math import ceil

from gradient_padding import freeze
from orbit_learner import Tree


def address_value(aux, k):
    index = aux & ((1 << k) - 1)
    return (aux >> (k + index)) & 1


def prune_address(tree, n, k, aux, copies=1):
    """Freeze independent gadgets and keep paths that query each indexed payload.

    Contract empty branches. If no leaf survives, return a zero leaf. Each
    node of the input tree is visited at most once even with repeated tests.
    """
    if n < 0 or k < 1 or copies < 1 or aux < 0:
        raise ValueError("invalid dimension or auxiliary assignment")
    width = k + (1 << k)
    if aux.bit_length() > width * copies:
        raise ValueError("auxiliary assignment exceeds padding width")
    indexed = {}
    correction = 0
    for i in range(copies):
        word = aux >> (i * width)
        address = word & ((1 << k) - 1)
        indexed[n + i * width + k + address] = 1 << i
        correction ^= address_value(word, k)
    all_hits = (1 << copies) - 1
    pending = [("visit", tree, 0)]
    output = []
    while pending:
        action, node, hit = pending.pop()
        if action == "join":
            one, zero = output.pop(), output.pop()
            if zero is None or one is None:
                output.append(one if zero is None else zero)
            else:
                output.append(Tree(bit=node.bit, zero=zero, one=one))
        elif node.bit < 0:
            output.append(Tree(label=node.label ^ correction) if hit == all_hits else None)
        elif node.bit >= n:
            child = node.one if (aux >> (node.bit - n)) & 1 else node.zero
            pending.append(("visit", child, hit | indexed.get(node.bit, 0)))
        else:
            pending.extend([("join", node, 0), ("visit", node.one, hit),
                            ("visit", node.zero, hit)])
    return output[0] if output[0] is not None else Tree(label=0)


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
