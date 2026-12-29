"""Verify the small obstruction to recursively matching interval ends.

The order uses one-based signed column numbers, with the top cell
positive. After decoding, step and column indices are zero-based.
The checks include the original three pages, the induced crease bits
and an explicit matching of the complete order.
"""
from functools import cache

from counterexamples import support
from flat import fold
from shortcuts import Path


ORDER = (
    -13, -12, -1, -24, 24, 1, 12, 13, 14, 11, 2, 23,
    -23, -18, 18, 7, 8, 17, -17, -8, -5, -4, -9, -16,
    16, 9, 4, 21, -21, -20, 20, 5, 6, 19, -19, -22,
    22, 3, 10, 15, -15, -10, -3, -6, -7, -2, -11, -14,
)


def mixed_matching(path, steps):
    """Return one matching, or None if every choice of partners fails."""
    @cache
    def visit(start, stop):
        if start == stop:
            return ()
        i = steps[start]
        if path.direction[i] < 0:
            rest = visit(start + 1, stop)
            if rest is not None:
                return rest
        for end in range(start + 1, stop):
            j = steps[end]
            if path.height[j] != path.height[i] + 1:
                continue
            if path.charge[j] + path.charge[i]:
                continue
            if sum(path.charge[k] for k in steps[start+1:end]):
                continue
            inside = visit(start + 1, end)
            after = visit(end + 1, stop)
            if inside is not None and after is not None:
                return ((i, j),) + inside + after
        return None

    return visit(0, len(steps))


def check_charge():
    """A second core separates the height condition from the charge."""
    order = (
        30, 25, -25, -24, 24, 31, 36, 1, -1, -36, -31, -6,
        6, 19, -19, -12, -13, -18, 18, 15, 10, 9, -9, -28,
        28, 27, -27, -22, 22, 33, 34, 3, -3, -34, -33, -4,
        4, 21, -21, -10, -15, -16, 16, 17, -17, -14, -11, -20,
        20, 5, -5, -32, -35, -2, 2, 35, 32, 23, -23, -26,
        26, 29, -29, -8, 8, 11, 14, 13, 12, 7, -7, -30,
    )
    rows = [[order.index(sign*i) for i in range(1, 37)] for sign in (1, -1)]
    path = Path(rows, -1)
    path.check_core()
    assert len(path.bits) == 106 and fold(path.compass)
    block = tuple(i for i in path.charge if 9 <= i <= 31)
    assert len(block) == 18
    first, last = block[0], block[-1]
    assert path.direction[first] == 1 and path.direction[last] == -1
    assert path.charge[first] == -path.charge[last]
    assert path.height[last] == path.height[first] + 1
    assert sum(path.charge[k] for k in block[1:-1]) == 2

    def vector(cut):
        return tuple(path.direction[i] * path.charge[i] * path.crossing(i, cut)
                     for i in block)

    assert vector(first) == vector(last+1) == (-1, -1) + (0,)*14 + (-1, -1)
    assert all(len(set(vector(k))) > 1 for k in range(first+1, last+1))
    assert mixed_matching(path, block) is None
    assert mixed_matching(path, block[1:-1]) == ()
    support(path, ((7, 9), (24, 34), (25, 33)))
    print("Width 36 passes the height test at steps 9 and 31, with interior charge 2.")
    return path


def replay():
    assert set(ORDER) == {sign*i for sign in (-1, 1) for i in range(1, 25)}
    rows = [[ORDER.index(sign*i) for i in range(1, 25)] for sign in (1, -1)]
    path = Path(rows, 1)
    path.check_core()
    assert len(path.bits) == 70
    assert path.compass == "NENWNWESNWNWNENSNNNSSSN"
    assert fold(path.compass)
    steps = tuple(path.charge)
    assert steps == (0, 2, 4, 7, 8, 10, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22)
    block = steps[2:12]

    def vector(cut):
        return tuple(path.direction[i] * path.charge[i] * path.crossing(i, cut)
                     for i in block)

    first, last = block[0], block[-1]
    assert vector(first) == vector(last+1) == (-1, 0, 0, 1, 1, 0, 0, 0, 0, 0)
    for k in range(first + 1, last + 1):
        v = vector(k)
        assert v[block.index(10)] == 1 and v[block.index(14)] == 0
        assert v[0] in (0, 1)
    assert [vector(i+1)[0] for i in block[:-1]] == [0, 0, 1, 1, 1, 0, 0, 0, 0]
    assert vector(first+1)[1:-1] == vector(last)[1:-1]
    assert (path.direction[first], path.direction[last]) == (1, -1)
    assert (path.height[first], path.height[last]) == (2, 1)
    assert sum(path.charge[i] for i in block[1:-1]) == -2
    assert mixed_matching(path, block[1:-1]) is not None
    assert mixed_matching(path, block) is None
    chords = ((0, 16), (2, 4), (7, 15), (8, 14), (10, 12))
    support(path, chords)
    assert mixed_matching(path, steps) is not None
    print(f"All {len(path.bits)} labels and three pages verified at width 24.")
    print("Steps 4 through 18 have no mixed matching. The open interior does.")
    print(f"The whole order admits {chords}.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    replay()
    check_charge()
