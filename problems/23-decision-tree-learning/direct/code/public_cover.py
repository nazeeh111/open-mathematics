"""Partial-cover approximation of public success oracles.

The learner sees the public incidence and witness procedures. It has
no oracle for a satisfying assignment or for an optimal set cover.
"""
from collections import Counter
from fractions import Fraction
from math import ceil

from pointers import run


def sample_size(rows, k, eps, delta):
    """Conservative integer bounds from the proposition (rounded up)."""
    if min(rows, k) < 1 or not 0 < eps < 1 or not 0 < delta < 1:
        raise ValueError("positive sizes and interior error probabilities required")
    # Use upper bounds by integer binary logarithms so that a real
    # logarithm just above an integer cannot round down.
    eps, delta = Fraction(eps), Fraction(delta)
    q = k * (ceil(2 / eps)-1).bit_length()
    bound = q * rows.bit_length() + (ceil(1 / delta)-1).bit_length()
    return q, ceil(2 * bound / (eps * eps))


def greedy(cover, reports, q):
    """Cover the most remaining reports at each step. Keep repeats."""
    if q < 0:
        raise ValueError("negative step count")
    weights = Counter(reports)
    if any(not 0 <= j < len(cover.members) for j in weights):
        raise ValueError("unknown element")
    chosen = []
    remaining = [sum(weights.values())]
    for _ in range(q):
        if not weights:
            break
        score = [0]*cover.rows
        for j, count in weights.items():
            for r in cover.members[j]:
                score[r] += count
        if not score or not max(score):
            raise ValueError("uncovered element")
        row = score.index(max(score))
        chosen.append(row)
        weights = Counter({j: n for j, n in weights.items()
                           if row not in cover.members[j]})
        remaining.append(sum(weights.values()))
    return tuple(chosen), tuple(remaining)


def learn(oracle, samples, q):
    """Return an ordinary tree for the raw predicate and its finite trace."""
    reports = []
    for x in samples:
        for j, (mask, word) in enumerate(oracle.terms):
            if x & mask == word:
                reports.append(j)
                break
    chosen, remaining = greedy(oracle.cover, reports, q)
    return oracle.compile_selection(chosen), chosen, remaining


def measured(tree, oracle, points):
    return sum(run(tree, x) != oracle(x) for x in points)
