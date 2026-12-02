"""Membership-query learning for decision trees of bounded relevance overlap."""

from dataclasses import dataclass
from fractions import Fraction
from math import ceil
from random import Random
from typing import Callable


class NoLowOverlapSplit(ValueError):
    """Every candidate split has more than width witnessed shared variables."""


@dataclass(frozen=True)
class Leaf:
    """An ordinary decision-tree leaf with one scalar label."""

    label: int

    def __call__(self, point: int) -> int:
        return self.label


@dataclass(frozen=True)
class Split:
    variable: int
    zero: "Hypothesis"
    one: "Hypothesis"

    def __call__(self, point: int) -> int:
        node = self
        while isinstance(node, Split):
            node = node.one if point & node.variable else node.zero
        return node(point)


Hypothesis = Leaf | Split


def _subsets(mask):
    """Enumerate submasks in the order of their compressed binary indices."""
    point = 0
    while True:
        yield point
        if point == mask:
            return
        point = (point - mask) & mask


def _freeze(mask, rng):
    """Draw independent unbiased values for the coordinates in mask."""
    return rng.getrandbits(mask.bit_length()) & mask


def _child_supports(query, fixed, variables, split, samples, rng):
    remaining = [bit for bit in variables if bit != split]
    remaining_mask = sum(remaining)
    if 1 << len(remaining) <= samples:
        rows = _subsets(remaining_mask)
    else:
        rows = (_freeze(remaining_mask, rng) for _ in range(samples))
    missing = [set(remaining), set(remaining)]
    for row in rows:
        for side, branch in enumerate((0, split)):
            if missing[side]:
                point = fixed | branch | row
                label = query(point)
                witnessed = {bit for bit in missing[side] if query(point ^ bit) != label}
                missing[side].difference_update(witnessed)
        if not any(missing):
            break
    return tuple(tuple(bit for bit in remaining if bit not in unseen) for unseen in missing)


def _materialize(query, fixed, variables):
    level = [Leaf(query(fixed | point)) for point in _subsets(sum(variables))]
    # Subsets are indexed with the first variable as the least significant bit.
    # Pair halves to assemble the tree from its last variable up to its root.
    for bit in reversed(variables):
        half = len(level) // 2
        level = [Split(bit, level[i], level[i + half]) for i in range(half)]
    return level[0]


def learn_overlap(
    query: Callable[[int], int],
    dimension: int,
    width: int,
    epsilon: float,
    failure: float,
    *,
    rng: Random | None = None,
) -> Hypothesis:
    """Learn with uniform error at most epsilon with probability 1 - failure.

    The target must admit a decision tree in which the two restricted child
    functions at each split have at most width relevant variables in common.
    Both the membership oracle and the returned hypothesis use integer inputs
    with bit i representing coordinate i. The learner can abort on targets
    outside the promise.
    """
    if dimension < 0 or width < 0:
        raise ValueError("dimension and width must be nonnegative")
    if not (0 < epsilon <= 1 and 0 < failure < 1):
        raise ValueError("epsilon must be in (0, 1] and failure in (0, 1)")
    if rng is None:
        rng = Random()

    # Two derivative tests per ordered pair of distinct variables per node.
    test_bound = 2 * (dimension + 1) * max(1, dimension * (dimension - 1))
    failure = Fraction(failure)
    tau = Fraction(epsilon) * failure / (16 * (dimension + 1)**2)
    # The bit length of the rounded-up ratio bounds its natural logarithm.
    # Integer and rational arithmetic keep the sample count conservative.
    log_budget = ceil(2 * test_bound / failure).bit_length()
    samples = ceil(Fraction(log_budget) / tau)

    work = [(0, tuple(1 << i for i in range(dimension)))]
    completed = []
    while work:
        task = work.pop()
        if isinstance(task, int):
            one = completed.pop()
            zero = completed.pop()
            completed.append(Split(task, zero, one))
            continue

        fixed, variables = task
        if len(variables) <= width:
            completed.append(_materialize(query, fixed, variables))
            continue

        for split in variables:
            zero, one = _child_supports(query, fixed, variables, split, samples, rng)
            if len(set(zero).intersection(one)) <= width:
                remaining_mask = sum(variables) ^ split
                zero_fixed = fixed | _freeze(remaining_mask ^ sum(zero), rng)
                one_fixed = fixed | split | _freeze(remaining_mask ^ sum(one), rng)
                # Assemble the split after building its zero and one subtrees.
                work.extend((split, (one_fixed, one), (zero_fixed, zero)))
                break
        else:
            raise NoLowOverlapSplit("No candidate split meets the witnessed overlap bound")

    return completed[0]
