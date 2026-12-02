"""Compile a bicriteria error estimator into an ordinary decision tree."""

from dataclasses import dataclass
from fractions import Fraction
from functools import cache
import math
import random

from orbit_learner import Tree


@dataclass(frozen=True)
class Restriction:
    fixed: int = 0
    ones: int = 0

    def child(self, bit, value):
        coordinate = 1 << bit
        return Restriction(self.fixed | coordinate, self.ones | (coordinate if value else 0))


@dataclass(frozen=True)
class _Prefix:
    bit: int = -1
    label: int = 1
    budget: int = 0
    zero: object = None
    one: object = None


def _ceiling_log2(value):
    exponent = 0
    while (1 << exponent) < value:
        exponent += 1
    return exponent


def compiler_parameters(size, epsilon, slack=1, factor=1):
    """Return macro depth h, round count D and required additive accuracy."""
    epsilon, slack, factor = map(Fraction, (epsilon, slack, factor))
    if not isinstance(size, int) or size < 1 or not 0 < epsilon <= 1:
        raise ValueError("size must be positive and epsilon must be in (0, 1]")
    if slack < 1 or factor < 1:
        raise ValueError("slack and factor must be at least one")
    depth = _ceiling_log2(2 * slack)
    rounds = _ceiling_log2(4 * size / epsilon)
    accuracy = epsilon / (12 * rounds * factor**rounds)
    return depth, rounds, accuracy


def compile_tree(n, oracle, estimator, size, epsilon, slack=1, factor=1,
                 failure=1 / 3, rng=None, *, exact=False):
    """Return a decision tree from a uniform MQ oracle with labels -1 or +1.

    estimator(restriction, budget) returns a number between the optimum
    conditional error at floor(slack*budget) leaves and factor times the
    optimum at budget leaves plus the accuracy from compiler_parameters.
    The estimator must satisfy those bounds simultaneously on all calls.
    The separate failure parameter bounds failure of label estimates.
    exact=True enumerates conditional label frequencies for finite checks.
    """
    depth, rounds, accuracy = compiler_parameters(size, epsilon, slack, factor)
    if not isinstance(n, int) or n < 0 or not 0 < failure < 1:
        raise ValueError("invalid dimension or confidence")
    rng = random.Random() if rng is None else rng
    slack = Fraction(slack)
    full = (1 << n) - 1

    # A macro root can have at most 2**depth active descendants. A single
    # prefix planner visits no more than (2*n+1)**depth restrictions.
    slots = (1 << (depth * rounds)) * (2 * n + 1)**depth
    # A binary logarithm upper bounds the natural logarithm in Hoeffding's bound.
    log_bound = _ceiling_log2(2 * slots / Fraction(failure))
    samples = 0 if exact else math.ceil(log_bound / (2 * accuracy**2))

    @cache
    def label_and_loss(restriction):
        if restriction.fixed == full:
            return oracle(restriction.ones), Fraction(0)
        if exact:
            free = full ^ restriction.fixed
            tail = free
            positives = int(oracle(restriction.ones) == 1)
            while tail:
                positives += oracle(restriction.ones | tail) == 1
                tail = (tail - 1) & free
            p = Fraction(positives, 1 << free.bit_count())
        else:
            free = full ^ restriction.fixed
            positives = sum(
                oracle(restriction.ones | (rng.getrandbits(n) & free)) == 1
                for _ in range(samples)
            )
            p = Fraction(positives, samples)
        return (1 if p >= Fraction(1, 2) else -1), min(p, 1 - p)

    @cache
    def estimated_error(restriction, budget):
        return Fraction(estimator(restriction, budget))

    def compile_macro(root, budget, rounds_left):
        if rounds_left == 0:
            return Tree(label=1)

        @cache
        def plan(restriction, remaining, allowance):
            label, value = label_and_loss(restriction)
            best = _Prefix(label=label)
            if restriction.fixed == full:
                return value, best
            if remaining == 0:
                for child_budget in range(1, allowance + 1):
                    active = estimated_error(restriction, child_budget)
                    if active < value:
                        value, best = active, _Prefix(budget=child_budget)
                return value, best
            if allowance == 1:
                return value, best
            free = full ^ restriction.fixed
            while free:
                low = free & -free
                bit = low.bit_length() - 1
                free ^= low
                left = restriction.child(bit, 0)
                right = restriction.child(bit, 1)
                for split in range(1, allowance):
                    left_value, left_plan = plan(left, remaining - 1, split)
                    right_value, right_plan = plan(right, remaining - 1, allowance - split)
                    score = (left_value + right_value) / 2
                    if score < value:
                        value = score
                        best = _Prefix(bit=bit, zero=left_plan, one=right_plan)
            return value, best

        def expand(restriction, prefix):
            if prefix.bit >= 0:
                return Tree(bit=prefix.bit,
                            zero=expand(restriction.child(prefix.bit, 0), prefix.zero),
                            one=expand(restriction.child(prefix.bit, 1), prefix.one))
            if prefix.budget:
                return compile_macro(restriction, math.floor(slack * prefix.budget), rounds_left - 1)
            return Tree(label=prefix.label)

        _, prefix = plan(root, depth, budget)
        return expand(root, prefix)

    return compile_macro(Restriction(), size, rounds)

def compile_from_tester(n, oracle, tester, size, epsilon, slack=1, factor=1,
                        failure=Fraction(1, 3), rng=None, *, exact_labels=False):
    """Adapt a gap tester to the compiler with a joint confidence guarantee.

    tester(restriction, budget, threshold, delta) uses fresh randomness.
    It accepts when opt_budget <= threshold and rejects when the optimum
    at floor(slack * budget) is > factor * threshold, with failure <= delta
    on promised inputs. The tester may access the original oracle by closure.
    """
    depth, rounds, accuracy = compiler_parameters(size, epsilon, slack, factor)
    if not isinstance(n, int) or n < 0 or not 0 < failure < 1:
        raise ValueError("invalid dimension or confidence")
    factor = Fraction(factor)
    slack = Fraction(slack)
    grid_steps = math.ceil(factor / (2 * accuracy))
    max_budget = math.ceil(size * slack**rounds)
    macro_nodes = 1 << (depth * rounds)
    max_estimates = macro_nodes * (2 * n + 1)**depth * max_budget
    per_test = Fraction(failure) / (2 * max_estimates * grid_steps)

    def estimate(restriction, budget):
        # The last threshold is 1/2, where a constant predictor suffices.
        for step in range(1, grid_steps):
            threshold = Fraction(step, 2 * grid_steps)
            if tester(restriction, budget, threshold, per_test):
                return factor * threshold
        return factor / 2

    return compile_tree(n, oracle, estimate, size, epsilon, slack, factor,
                        Fraction(failure) / 2, rng, exact=exact_labels)

def compile_from_value(n, oracle, value_estimate, size, epsilon, approximation=1,
                       failure=Fraction(1, 3), rng=None, *, exact_labels=False):
    """Use a J <= estimate <= approximation*J regularized-value callback.

    value_estimate(restriction, penalty, delta) estimates the minimum over
    ordinary trees of conditional uniform error plus penalty times leaves.
    The callback is an explicit prerequisite and receives its own failure budget.
    """
    approximation = Fraction(approximation)
    if approximation < 1:
        raise ValueError("approximation must be at least one")

    def tester(restriction, budget, threshold, delta):
        estimate = value_estimate(restriction, threshold / budget, delta)
        return estimate <= 2 * approximation * threshold

    return compile_from_tester(n, oracle, tester, size, epsilon,
                               2 * approximation, 2 * approximation,
                               failure, rng, exact_labels=exact_labels)
