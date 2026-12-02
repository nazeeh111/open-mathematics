"""Finite reference implementation of tester-guided block tree search."""

from dataclasses import dataclass
from fractions import Fraction
from functools import cache

from overlap import Leaf, Split


@dataclass(frozen=True)
class _Open:
    budget: int


@dataclass(frozen=True)
class _Branch:
    variable: int
    zero: "_Prefix"
    one: "_Prefix"


_Prefix = Leaf | _Open | _Branch


def build_dt(dimension, leaf_budget, block_depth, blocks, expansion_factor,
             leaf_error, estimate):
    """Return an ordinary tree by minimizing each block's conditional score.

    A restriction is given by a fixed-bit mask and the raw bits set to one.
    The callback leaf_error(mask, point) returns the best constant label and
    its exact conditional error. The callback estimate(mask, point, t) scores
    an open frontier child with tentative budget t. It is assumed to obey
    opt_(expansion_factor*t) <= C*estimate + gamma and estimate <= opt_t + gamma
    for the constants in the tester guarantee.

    Every labeled stop costs one unit of budget. Open children are allowed at
    block_depth and get expansion_factor times their tentative budget in the
    next block. Scores use independent uniform probabilities of free bits.
    """
    if not isinstance(dimension, int) or dimension < 0:
        raise ValueError("dimension must be a nonnegative integer")
    if not isinstance(blocks, int) or blocks < 0:
        raise ValueError("blocks must be a nonnegative integer")
    if any(not isinstance(value, int) or value <= 0
           for value in (leaf_budget, block_depth, expansion_factor)):
        raise ValueError("budgets, block depth and expansion factor must be positive integers")
    variables = tuple(1 << i for i in range(dimension))
    full_mask = (1 << dimension) - 1

    @cache
    def stop(mask, point):
        label, error = leaf_error(mask, point)
        return Fraction(error), Leaf(label)

    @cache
    def frontier_score(mask, point, budget):
        return Fraction(estimate(mask, point, budget))

    @cache
    def prefix(mask, point, budget, depth):
        best_score, best_plan = stop(mask, point)
        if mask == full_mask:
            return best_score, best_plan
        if depth == 0:
            for tentative_budget in range(1, budget + 1):
                score = frontier_score(mask, point, tentative_budget)
                if score < best_score:
                    best_score, best_plan = score, _Open(tentative_budget)
            return best_score, best_plan

        for variable in variables:
            if mask & variable:
                continue
            child_mask = mask | variable
            for zero_budget in range(1, budget):
                zero_score, zero = prefix(child_mask, point, zero_budget, depth - 1)
                one_score, one = prefix(child_mask, point | variable,
                                        budget - zero_budget, depth - 1)
                score = (zero_score + one_score) / 2
                if score < best_score:
                    best_score, best_plan = score, _Branch(variable, zero, one)
        return best_score, best_plan

    def materialize(plan, mask, point, blocks_left):
        if isinstance(plan, Leaf):
            return plan
        if isinstance(plan, _Open):
            return build(mask, point, expansion_factor * plan.budget, blocks_left - 1)
        child_mask = mask | plan.variable
        return Split(plan.variable, materialize(plan.zero, child_mask, point, blocks_left),
                     materialize(plan.one, child_mask, point | plan.variable, blocks_left))

    def build(mask, point, budget, blocks_left):
        if not blocks_left or mask == full_mask:
            return stop(mask, point)[1]
        depth = min(block_depth, dimension - mask.bit_count())
        _, plan = prefix(mask, point, budget, depth)
        return materialize(plan, mask, point, blocks_left)

    return build(0, 0, leaf_budget, blocks)
