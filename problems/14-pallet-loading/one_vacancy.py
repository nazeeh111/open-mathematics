"""Exact one-vacancy criterion and a constant-size packing construction."""

from math import gcd


def _check_dimensions(A, B, a, b):
    if min(A, B) < 1 or min(a, b) < 2 or gcd(a, b) != 1:
        raise ValueError("require positive pallet sides and coprime tile sides at least two")


def _leg_residues(A, B, modulus):
    return tuple(
        residue
        for residue, pallet_residue in ((0, 1), (modulus - 1, modulus - 1))
        if A % modulus == B % modulus == pallet_residue
    )


def find_hole(A, B, a, b):
    """Return a feasible hole for a positive-count packing, or None."""
    _check_dimensions(A, B, a, b)
    inverse = pow(a, -1, b)
    period = a * b
    for r_a in _leg_residues(A, B, a):
        for r_b in _leg_residues(A, B, b):
            least = r_a + a * ((r_b - r_a) * inverse % b)
            if least == 0:
                least = period
            if least <= min(A, B) - 2:
                return least, least
    return None


def _bands(length, a, b):
    count_b = length * pow(b, -1, a) % a
    return length - b * count_b, b * count_b


def _arm_grids(x, y, width, height, a, b):
    if width % a == 0 and height % b == 0:
        yield x, y, width, height, a, b
    elif width % b == 0 and height % a == 0:
        yield x, y, width, height, b, a
    elif width % (a * b) == 0:
        height_a, height_b = _bands(height, a, b)
        if height_a:
            yield x, y, width, height_a, b, a
        if height_b:
            yield x, y + height_a, width, height_b, a, b
    else:
        width_a, width_b = _bands(width, a, b)
        if width_a:
            yield x, y, width_a, height, a, b
        if width_b:
            yield x + width_a, y, width_b, height, b, a


def one_vacancy_grids(A, B, a, b, x, y):
    """Tile the mask except (x, y), or return None if it is infeasible.

    Each grid is (x, y, width, height, tile_width, tile_height).
    The empty 1 by 1 mask admits an empty tiling.
    """
    _check_dimensions(A, B, a, b)
    if (A, B, x, y) == (1, 1, 0, 0):
        return ()
    left, right, down, up = x, A - 1 - x, y, B - 1 - y
    legs = (left, right, down, up)
    if min(legs) < 1:
        return None
    for modulus in (a, b):
        allowed = _leg_residues(A, B, modulus)
        if len({leg % modulus for leg in legs}) != 1 or x % modulus not in allowed:
            return None
    arms = (
        (0, 0, left + 1, down),
        (x + 1, 0, right, down + 1),
        (x, y + 1, right + 1, up),
        (0, y, left, up + 1),
    )
    return tuple(grid for arm in arms for grid in _arm_grids(*arm, a, b))
