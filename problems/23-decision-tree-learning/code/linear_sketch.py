"""Compile an explicit Boolean linear sketch to an ordinary decision tree."""

from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from math import ceil

from overlap import Hypothesis, Leaf, Split


@dataclass(frozen=True)
class CompiledSketch:
    tree: Hypothesis
    objective: Fraction
    uniform_error: Fraction
    leaves: int
    depth_limit: int


def _reduce(vector, basis):
    for row in basis:
        if vector & (1 << (row.bit_length() - 1)):
            vector ^= row
    return vector


def _basis(vectors):
    """Return the canonical reduced binary basis, highest pivot first."""
    basis = ()
    for vector in vectors:
        row = _reduce(vector, basis)
        if row:
            pivot = 1 << (row.bit_length() - 1)
            updated = (old ^ row if old & pivot else old for old in basis)
            basis = tuple(sorted((*updated, row), reverse=True))
    return basis


def _span(basis):
    points = [0]
    for row in basis:
        points.extend(point ^ row for point in points[:])
    return points


@dataclass(frozen=True)
class _Transition:
    inside: tuple[int, ...]
    outside: tuple[tuple[int, int], ...]


@dataclass(frozen=True)
class _Plan:
    error: Fraction
    leaves: int
    label: int
    split: _Transition | None = None

    def cost(self, conditional_penalty):
        return self.error + conditional_penalty * self.leaves


def optimize_linear_sketch(columns, labels, depth_limit, penalty):
    """Minimize uniform error plus penalty times leaves among depth-limited trees.

    Coordinate i contributes columns[i] to the sketch when input bit i is 1.
    Columns are nonnegative binary vectors encoded as integers. The entries of
    labels give the Boolean target by sketch value. The columns must span the
    sketch space. The returned tree queries individual original bit masks.

    Before the first span drop, all assignments to a fixed query set leave the
    same affine sketch space. Their residual targets differ only by flips of
    the unqueried input bits. An optimum can therefore use the same query
    order up to that drop. Reordering its prefix to test the columns outside
    the first surviving hyperplane first preserves depth, error, and size.
    """
    columns = tuple(columns)
    labels = tuple(labels)
    if not labels or len(labels) & (len(labels) - 1):
        raise ValueError("label count must be a positive power of two")
    if any(label not in (0, 1) for label in labels):
        raise ValueError("sketch labels must be binary")
    labels = tuple(map(int, labels))
    if any(not isinstance(column, int) or not 0 <= column < len(labels)
           for column in columns):
        raise ValueError("columns must be integer vectors in the sketch space")
    root = _basis(columns)
    if 1 << len(root) != len(labels):
        raise ValueError("columns must span the sketch space")
    penalty = Fraction(penalty)
    if not isinstance(depth_limit, int) or depth_limit < 0 or penalty < 0:
        raise ValueError("depth must be a nonnegative integer and penalty nonnegative")
    depth_limit = min(depth_limit, len(columns))
    indexed_columns = tuple((1 << i, column) for i, column in enumerate(columns) if column)

    @cache
    def flat_points(basis):
        return _span(basis)

    @cache
    def transitions(basis):
        # Earlier blocks removed only columns outside their surviving flats.
        # Thus every original column in this flat is still available.
        available = tuple((bit, column) for bit, column in indexed_columns
                          if _reduce(column, basis) == 0)
        # Reduced bases identify functionals using only their pivot coordinates.
        pivots = tuple(1 << (row.bit_length() - 1) for row in basis)
        choices = []
        for normal in _span(pivots)[1:]:
            inside = []
            outside = []
            for bit, column in available:
                if (column & normal).bit_count() & 1:
                    outside.append((bit, column))
                else:
                    inside.append(column)
            if len(outside) > depth_limit:
                continue
            inside_basis = _basis(inside)
            # A single query can first decrease the span by only one dimension.
            if len(inside_basis) == len(basis) - 1:
                choices.append(_Transition(inside_basis, tuple(outside)))
        return tuple(choices)

    @cache
    def plan(basis, syndrome, depth):
        points = flat_points(basis)
        positives = sum(labels[syndrome ^ point] for point in points)
        label = int(2 * positives > len(points))
        errors = len(points) - positives if label else positives
        best = _Plan(Fraction(errors, len(points)), 1, label)
        # One extra conditional leaf contributes penalty independently of the
        # 2**(-depth) probability of reaching this state at the root.
        conditional_penalty = penalty * (1 << depth)
        best_cost = best.cost(conditional_penalty)

        if best.error > conditional_penalty and depth < depth_limit:
            for transition in transitions(basis):
                block_size = len(transition.outside)
                child_depth = depth + block_size
                if (child_depth > depth_limit
                        or conditional_penalty * (1 << block_size) >= best_cost):
                    continue
                zero = _reduce(syndrome, transition.inside)
                one = _reduce(syndrome ^ transition.outside[0][1], transition.inside)
                left = plan(transition.inside, zero, child_depth)
                right = plan(transition.inside, one, child_depth)
                # Each hyperplane coset receives half the block assignments.
                multiplicity = 1 << (block_size - 1)
                candidate = _Plan((left.error + right.error) / 2,
                                  multiplicity * (left.leaves + right.leaves),
                                  label, transition)
                cost = candidate.cost(conditional_penalty)
                if cost < best_cost:
                    best = candidate
                    best_cost = cost
        return best

    def build(basis, shift, depth):
        choice = plan(basis, _reduce(shift, basis), depth)
        transition = choice.split
        if transition is None:
            return Leaf(choice.label)

        def expand(index, current_shift):
            if index == len(transition.outside):
                return build(transition.inside, current_shift, depth + index)
            bit, column = transition.outside[index]
            # Retain the actual sum before choosing its canonical coset state.
            return Split(bit, expand(index + 1, current_shift),
                         expand(index + 1, current_shift ^ column))

        return expand(0, shift)

    optimum = plan(root, 0, 0)
    return CompiledSketch(build(root, 0, 0), optimum.cost(penalty), optimum.error,
                          optimum.leaves, depth_limit)


def compile_linear_sketch(columns, labels, leaf_budget, epsilon):
    """Return an epsilon-accurate tree with at most twice the promised budget.

    The guarantee assumes the sketched target has an exact tree with at most
    leaf_budget leaves. The optimization also runs without that promise.
    Truncating an exact tree at the chosen depth costs at most epsilon / 4
    in error. It retains at most leaf_budget leaves, so the optimum objective
    is at most epsilon / 2.
    """
    epsilon = Fraction(epsilon)
    if not isinstance(leaf_budget, int) or leaf_budget <= 0 or not 0 < epsilon <= 1:
        raise ValueError("leaf budget must be positive and epsilon in (0, 1]")
    penalty = epsilon / (4 * leaf_budget)
    depth_limit = (ceil(1 / penalty) - 1).bit_length()
    return optimize_linear_sketch(columns, labels, depth_limit, penalty)
