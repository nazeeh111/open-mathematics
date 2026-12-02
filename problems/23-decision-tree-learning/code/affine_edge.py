"""Compile padded affine edge indicators on the uniform Boolean cube."""

from collections import Counter
from fractions import Fraction
from itertools import chain, combinations
from math import ceil

from linear_sketch import compile_linear_sketch
from overlap import Leaf, Split


def _best_span(columns):
    counts = Counter(columns)
    nonzero = sorted(counts.keys() - {0})
    candidates = chain(((0,),), ((0, column) for column in nonzero),
                       ((0, first, second, first ^ second)
                        for first, second in combinations(nonzero, 2)))
    return max(candidates, key=lambda span: sum(counts[column] for column in span))


def _eliminate(equations, rank_limit):
    basis = {}
    for row, value in equations:
        while row:
            pivot = row.bit_length() - 1
            if pivot not in basis:
                basis[pivot] = row, value
                if len(basis) > rank_limit:
                    return None
                break
            prior_row, prior_value = basis[pivot]
            row ^= prior_row
            value ^= prior_value
        else:
            if value:
                return None
    return tuple(basis.values())


def _to_sketch(systems, dimension):
    rows = (row for system in systems for row, _ in system)
    basis = _eliminate(((row, 0) for row in rows), dimension)
    pivots = {row.bit_length() - 1: (row, 1 << i)
              for i, (row, _) in enumerate(basis)}

    def express(row):
        mask = 0
        while row:
            prior_row, bit = pivots[row.bit_length() - 1]
            row ^= prior_row
            mask ^= bit
        return mask

    columns = [0] * dimension
    for row, sketch_bit in pivots.values():
        while row:
            bit = row & -row
            columns[bit.bit_length() - 1] |= sketch_bit
            row ^= bit

    encoded = [tuple((express(row), value) for row, value in system)
               for system in systems]
    labels = [int(any(all((mask & point).bit_count() % 2 == value
                          for mask, value in system)
                      for system in encoded))
              for point in range(1 << len(basis))]
    return columns, labels


def compile_affine_edge(columns, offset, edges, leaf_budget, epsilon):
    """Return an ordinary decision tree for a padded affine edge indicator.

    Input bit i contributes columns[i] to the vertex flags by XOR. An input
    is positive if its flags equal a key of edges and every listed equation
    (mask, value) for that key has parity value on the input. Each key must
    be a weight-two mask. The budget refers to an exact tree for this target.
    """
    columns = tuple(columns)
    equations_by_edge = {edge: tuple(rows) for edge, rows in edges.items()}
    epsilon = Fraction(epsilon)
    if not isinstance(leaf_budget, int) or leaf_budget <= 0 or not 0 < epsilon <= 1:
        raise ValueError("leaf budget must be positive and epsilon in (0, 1]")
    if not isinstance(offset, int) or offset < 0 or any(
            not isinstance(column, int) or column < 0 for column in columns):
        raise ValueError("vertex flags must be nonnegative integer masks")
    if any(not isinstance(edge, int) or edge <= 0 or edge.bit_count() != 2
           for edge in equations_by_edge):
        raise ValueError("edges must have exactly two vertex flags")
    if any(not isinstance(row, int) or row < 0 or row.bit_length() > len(columns)
           or value not in (0, 1)
           for rows in equations_by_edge.values() for row, value in rows):
        raise ValueError("padding must consist of input masks with binary values")
    if not equations_by_edge:
        return Leaf(0)

    span = _best_span(columns)
    outside = tuple((1 << i, column) for i, column in enumerate(columns)
                    if column not in span)
    depth_limit = (ceil(4 * leaf_budget / epsilon) - 1).bit_length()
    if len(outside) > depth_limit:
        return Leaf(0)

    fixed_mask = sum(bit for bit, _ in outside)
    flag_rows = {}
    for i, column in enumerate(columns):
        if not (1 << i) & fixed_mask:
            while column:
                flag = column & -column
                flag_rows[flag] = flag_rows.get(flag, 0) | (1 << i)
                column ^= flag
    rank_limit = (ceil(32 / epsilon) - 1).bit_length()

    def compile_branch(shift, fixed_point):
        systems = []
        for delta in span:
            rows = equations_by_edge.get(shift ^ delta)
            if rows is None:
                continue
            flag_equations = [(row, int(bool(delta & flag)))
                              for flag, row in flag_rows.items()]
            pad_equations = [(row & ~fixed_mask,
                              value ^ ((row & fixed_point).bit_count() % 2))
                             for row, value in rows]
            system = _eliminate((*flag_equations, *pad_equations), rank_limit)
            if system is not None:
                systems.append(system)
        if not systems:
            return Leaf(0)
        local_columns, labels = _to_sketch(systems, len(columns))
        return compile_linear_sketch(local_columns, labels, leaf_budget, epsilon).tree

    def expand(index, shift, fixed_point):
        if index == len(outside):
            return compile_branch(shift, fixed_point)
        bit, column = outside[index]
        return Split(bit, expand(index + 1, shift, fixed_point),
                     expand(index + 1, shift ^ column, fixed_point | bit))

    return expand(0, offset, 0)
