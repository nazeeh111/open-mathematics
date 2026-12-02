"""Recover an unknown binary linear sketch by uniform random restriction."""
from random import Random

from coset_fourier import linear_combination
from overlap import Leaf


def recover_sketch(oracle, n, rank_bound, rng=None, extra_bits=3):
    """Return binary columns and an index table, or None on failed recovery.

    For f(x)=h(Ax) with rank(A)<=rank_bound, the result represents f exactly
    except with probability at most 2**(-extra_bits) over the random slice.
    No correctness guarantee outside that promise.
    """
    if min(n, rank_bound, extra_bits) < 0:
        raise ValueError("negative dimension or confidence padding")
    rng = Random() if rng is None else rng
    width = min(n, rank_bound + extra_bits)
    if width == n:
        return tuple(1 << i for i in range(n)), tuple(oracle(x) for x in range(1 << n))
    directions = [rng.getrandbits(n) for _ in range(width)]
    points = [linear_combination(directions, z) for z in range(1 << width)]
    labels = tuple(oracle(x) for x in points)
    patterns = {}
    for shift in range(len(labels)):
        pattern = tuple(labels[z ^ shift] for z in range(len(labels)))
        patterns.setdefault(pattern, shift)
    columns = []
    for i in range(n):
        pattern = tuple(oracle(x ^ (1 << i)) for x in points)
        if pattern not in patterns:
            return None
        columns.append(patterns[pattern])

    # The chosen shifts can lie in a proper subspace of the slice. Express
    # that image in full-rank coordinates for the explicit-table compiler.
    pivots = {}
    basis = []
    compact = []
    for col in columns:
        residual = col
        coords = 0
        while residual:
            high = residual.bit_length()
            if high not in pivots:
                new = 1 << len(basis)
                basis.append(residual)
                pivots[high] = (residual, new)
            row, coordinate = pivots[high]
            coords ^= coordinate
            residual ^= row
        compact.append(coords)
    return tuple(compact), tuple(labels[linear_combination(basis,z)]
                                 for z in range(1 << len(basis)))


def learn_from_sketch_queries(oracle, n, rank_bound, size, epsilon, rng=None):
    """Return an ordinary decision tree under both the rank and size promises."""
    from linear_sketch import compile_linear_sketch
    recovered = recover_sketch(oracle, n, rank_bound, rng)
    if recovered is None:
        return Leaf(0)
    columns, labels = recovered
    return compile_linear_sketch(columns, labels, size, epsilon).tree


def learn_sparse_sketch(oracle, n, support_bound, size, epsilon, rng=None):
    """Learn a small tree whose positive set is a union of at most M parallel fibers."""
    from fractions import Fraction
    from math import ceil

    epsilon = Fraction(epsilon)
    if n < 0 or support_bound < 0 or size < 1 or not 0 < epsilon <= 1:
        raise ValueError("invalid dimension, support, size, or accuracy")
    if support_bound == 0:
        return Leaf(0)
    rng = Random() if rng is None else rng
    samples = ceil(32 / epsilon**2)
    positives = sum(oracle(rng.getrandbits(n)) for _ in range(samples))
    if 2 * positives <= epsilon * samples:
        return Leaf(0)
    # If the estimate was accurate to epsilon/4, density exceeds epsilon/4.
    bound = ceil(4 * support_bound / epsilon)
    return learn_from_sketch_queries(oracle, n, (bound-1).bit_length(), size, epsilon, rng)
