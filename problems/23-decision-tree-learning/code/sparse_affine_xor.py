"""Compile XORs of sparse affine factors to ordinary bit decision trees."""

from fractions import Fraction

from linear_sketch import _basis, compile_linear_sketch
from overlap import Hypothesis, Leaf, Split


def _factor_tree(columns, offset, positive_syndromes, leaf_budget, delta):
    basis = _basis(columns)
    pivots = tuple(1 << (row.bit_length() - 1) for row in basis)

    def coordinates(point):
        encoded = 0
        for index, (row, pivot) in enumerate(zip(basis, pivots)):
            if point & pivot:
                encoded |= 1 << index
                point ^= row
        return encoded if point == 0 else None

    positives = set()
    for syndrome in positive_syndromes:
        point = coordinates(syndrome ^ offset)
        if point is not None:
            positives.add(point)

    image_size = 1 << len(basis)
    if len(positives) <= delta * image_size:
        return Leaf(0), 1
    if len(positives) == image_size:
        return Leaf(1), 1

    # The density check bounds the table by the positive list length / delta.
    local_columns = tuple(coordinates(column) for column in columns)
    labels = tuple(int(point in positives) for point in range(image_size))
    budget = 1
    while budget <= 2 * leaf_budget:
        result = compile_linear_sketch(local_columns, labels, budget, delta)
        if result.uniform_error <= delta and result.leaves <= 2 * budget:
            return result.tree, result.leaves
        budget *= 2
    raise ValueError("factor could not be compiled within the global leaf promise")


def _combine(factors, parity):
    if not factors:
        return Leaf(parity)

    # Expand a separate continuation below each leaf to produce an ordinary
    # tree even when different paths compute identical continuations.
    work = [(0, factors[0][0], parity)]
    completed = []
    while work:
        task = work.pop()
        if isinstance(task, int):
            one = completed.pop()
            zero = completed.pop()
            completed.append(Split(task, zero, one))
            continue

        index, node, parity = task
        if isinstance(node, Leaf):
            parity ^= node.label
            index += 1
            if index == len(factors):
                completed.append(Leaf(parity))
            else:
                work.append((index, factors[index][0], parity))
        else:
            bit = node.variable << factors[index][1]
            work.extend((bit, (index, node.one, parity), (index, node.zero, parity)))
    return completed[0]


def compile_sparse_affine_xor(factors, leaf_budget, epsilon) -> Hypothesis:
    """Compile an XOR of affine indicators on disjoint concatenated bit ranges.

    Each factor is a triple (columns, offset, positive_syndromes). Its label
    is one if offset XOR the columns selected by its input equals a listed
    ambient syndrome. Factor zero uses the least significant bits, followed
    by factor one and so on.

    If the target has an exact tree with at most leaf_budget leaves, the
    result has uniform error at most epsilon and at most leaf_budget**3
    leaves. The compiler may raise ValueError outside the size promise.
    """
    epsilon = Fraction(epsilon)
    if not isinstance(leaf_budget, int) or leaf_budget <= 0 or not 0 < epsilon <= 1:
        raise ValueError("leaf budget must be positive and epsilon in (0, 1]")
    factors = tuple(factors)
    if not factors:
        return Leaf(0)
    delta = epsilon / (2 * len(factors))

    compiled = []
    parity = 0
    bit_offset = 0
    total_leaves = 1
    output_limit = leaf_budget ** 3
    for columns, offset, positive_syndromes in factors:
        columns = tuple(columns)
        positive_syndromes = tuple(positive_syndromes)
        if not isinstance(offset, int) or offset < 0 or any(
                not isinstance(mask, int) or mask < 0
                for mask in (*columns, *positive_syndromes)):
            raise ValueError("affine columns, offset, and syndromes must be nonnegative integers")

        tree, leaves = _factor_tree(columns, offset, positive_syndromes, leaf_budget, delta)
        total_leaves *= leaves
        if total_leaves > output_limit:
            raise ValueError("compiled XOR exceeds the global leaf limit")
        if isinstance(tree, Leaf):
            parity ^= tree.label
        else:
            compiled.append((tree, bit_offset))
        bit_offset += len(columns)

    return _combine(compiled, parity)
