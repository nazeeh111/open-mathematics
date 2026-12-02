"""Membership-query recovery of heavy Walsh coefficients in an affine coset."""

import math
import random


def parity(mask):
    return mask.bit_count() & 1


def character(mask):
    return 1 - 2 * parity(mask)


def heavy_coset_coefficients(n, oracle, offset, basis, threshold, failure, rng=None):
    """Return a list containing every coset coefficient of magnitude >= threshold.

    With probability >= 1-failure, every returned coefficient has magnitude
    >= threshold/2. An empty list can also signal a failed confidence event.
    'basis' contains independent binary masks spanning the desired directions.
    For rank r and threshold τ, the routine tests at most
    max(1, 2*r*floor(4/τ²)) prefixes. Each test uses
    ceil(32*log(2*max_tests/failure)/τ⁴) pairs of oracle queries.
    The per-pair work uses O(n) operations on words of at most n bits.
    """
    if n < 0 or not 0 <= offset < 1 << n:
        raise ValueError("invalid input dimension or offset")
    if not 0 < threshold <= 1 or not 0 < failure < 1:
        raise ValueError("invalid threshold or failure probability")
    basis = tuple(basis)
    pivots = {}
    for row in basis:
        if not 0 < row < 1 << n:
            raise ValueError("invalid basis element")
        reduced = row
        while reduced and reduced.bit_length() in pivots:
            reduced ^= pivots[reduced.bit_length()]
        if not reduced:
            raise ValueError("dependent basis")
        pivots[reduced.bit_length()] = reduced

    if rng is None:
        rng = random.Random()
    rank = len(basis)
    cap = math.floor(4 / threshold**2)
    max_tests = max(1, 2 * rank * cap)
    samples = math.ceil(32 * math.log(2 * max_tests / failure) / threshold**4)

    def transformed(value):
        return oracle(value) * character(offset & value)

    # Orthogonality in the first uniform point pairs identical frequencies.
    # The kernel average filters them to span(basis) after modulation.
    # The signed prefix average selects those with the trial prefix.
    directions, kernel = dual_directions(n, basis)
    prefixes = [0]
    depths = range(1, rank + 1) if rank else (0,)
    for depth in depths:
        candidates = []
        for prefix in prefixes:
            extensions = (prefix, prefix | (1 << (depth - 1))) if depth else (0,)
            for extension in extensions:
                total = 0
                for _ in range(samples):
                    first = rng.getrandbits(n)
                    # Keep the remaining coset coordinates shared and sample
                    # the coordinates outside the coset basis independently.
                    flip = rng.getrandbits(depth)
                    second = first ^ linear_combination(directions, flip)
                    second ^= linear_combination(kernel, rng.getrandbits(len(kernel)))
                    total += transformed(first) * transformed(second) * character(extension & flip)
                if total >= samples * threshold**2 / 2:
                    candidates.append(extension)
        if len(candidates) > cap:
            return []
        prefixes = candidates
        if not prefixes:
            break

    return [offset ^ linear_combination(basis, prefix) for prefix in prefixes]


def linear_combination(rows, coefficients):
    result = 0
    for i, row in enumerate(rows):
        if coefficients >> i & 1:
            result ^= row
    return result


def dual_directions(n, basis):
    """Find vectors with pairing matrix I against independent rows and their nullspace."""
    rows = list(basis)
    auxiliary = [1 << i for i in range(len(basis))]
    pivot_columns = []
    for index in range(len(rows)):
        pivot = rows[index] & -rows[index]
        pivot_columns.append(pivot)
        for other in range(len(rows)):
            if other != index and rows[other] & pivot:
                rows[other] ^= rows[index]
                auxiliary[other] ^= auxiliary[index]

    directions = [0] * len(basis)
    for row, pivot in enumerate(pivot_columns):
        for col in range(len(basis)):
            if auxiliary[row] >> col & 1:
                directions[col] |= pivot

    used_columns = sum(pivot_columns)
    kernel = []
    for col in range(n):
        free = 1 << col
        if not used_columns & free:
            vector = free
            for row, pivot in zip(rows, pivot_columns):
                if row & free:
                    vector |= pivot
            kernel.append(vector)
    return directions, kernel
