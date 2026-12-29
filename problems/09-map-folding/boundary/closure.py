"""Check the closed-set reduction with the original three noncrossing pages.

Step numbers are zero-based column numbers. A pivot is the cut *before*
the column of that number. The two WEAVE constants use one-based
ordinals among straight steps to reproduce the independent review.
The choice of pivot in the examples is not assumed in the reduction.
"""
from itertools import combinations

from cancellation import check_weave
from chain_example import wind
from counterexamples import interior
from excursions import children
from flat import fold
from returns import ORDER_54, ORDER_56, read, trace
from shortcuts import Path, alternates
from wide_example import insert_copy
from windows import ORDER, check_charge


def needed(path):
    """Least set containing the first cut's support and closed at its steps."""
    def nonzero(x):
        return {i for i in path.charge if wind(path, i, x)}

    found = nonzero(1)
    todo = list(found)
    while todo:
        i = todo.pop()
        more = (nonzero(i) | nonzero(i+1)) - found
        found.update(more)
        todo.extend(more)
    assert found and all(path.desc[i] for i in found)
    assert all(i in found for i in path.charge if path.desc[i] & found)
    return found


def consecutive(path, wanted, pivot):
    """Return the proposed pairs, including any with a failed numerical test."""
    pairs = []
    for p in sorted(wanted):
        if path.direction[p] < 0:
            continue
        group = [p] + [j for j in children(path, p) if path.direction[j] < 0]
        group.sort(key=lambda j: (j < pivot, j))
        assert len(group) % 2 == 0
        j = group[group.index(p) ^ 1]
        x, y = sorted((p, j))
        assert path.charge[x] == -path.charge[y]
        for i in path.charge:
            assert wind(path, i, x) == wind(path, i, y+1)
            assert wind(path, i, x+1) == wind(path, i, y)
        pairs.append((x, y))
    assert len({i for pair in pairs for i in pair}) == 2*len(pairs)
    assert not any(alternates(a, b) for a, b in combinations(pairs, 2))
    return sorted(pairs)


def fails(path, pairs):
    return [(x, y) for x, y in pairs
            if path.height[y] != path.height[x]+1 or interior(path, x, y)]


def verify(path, wanted, pivot):
    """Verify a proposed application of the reduction, including all gaps."""
    path.check_core()
    assert wanted == needed(path)
    pairs = consecutive(path, wanted, pivot)
    assert not fails(path, pairs)
    keep = wanted | {i for pair in pairs for i in pair}
    for i in keep:
        for j in path.charge.keys() - wanted:
            assert wind(path, j, i) == wind(path, j, i+1) == 0
    left = 0
    for right in sorted(keep) + [path.n-1]:
        gap = [i for i in path.charge if left <= i < right]
        if gap:
            i = gap[0]
            assert right-i < path.n-1
            q = Path([r[i:right+1] for r in path.rows], path.direction[i])
            q.check_active()
            assert q.height == path.height[i:right+1]
        left = right+1
    return pairs


# Orders from independent tests of the chronological rule.
ORDER_32 = (
    -5, -20, 20, 25, -25, -28, -29, -24, 24, 21, -21, -4, -1, -7, -18, 18,
    17, -17, -10, 10, 11, -11, -14, 14, 7, -32, 32, 1, 4, 29, 28, 5, 6, 27,
    30, 3, 2, 31, -31, 8, 13, -13, -12, 12, 9, -9, -8, -2, -3, -22, 22, 23,
    -23, -30, -27, -26, 26, 15, -15, -16, 16, 19, -19, -6,
)
WEAVE_32 = (
    (1, 16), (2, 3), (4, 7), (5, 6), (8, 11), (9, 10), (12, 15), (13, 14),
    (17, 18), (19, 22), (20, 21), (23, 24), (25, 26),
)

ORDER_46 = (
    -5, -34, 34, 39, -39, -42, -43, -38, 38, 35, -35, -4, -1, -7, -32, 32,
    21, -21, -18, 18, 7, 10, 15, -15, -24, 24, 29, -29, -10, -46, -11, -28,
    28, 25, -25, -14, 14, 11, 46, 1, 4, 43, 42, 5, 6, 41, 44, 3, 2, 45, 12,
    13, -13, -26, 26, 27, -27, -12, -45, -9, -30, 30, 23, -23, -16, 16, 9,
    8, 17, -17, -22, 22, 31, -31, -8, -2, -3, -36, 36, 37, -37, -44, -41,
    -40, 40, 19, -19, -20, 20, 33, -33, -6,
)
WEAVE_46 = (
    (1, 30), (2, 3), (4, 15), (5, 14), (6, 13), (7, 12), (8, 11), (9, 10),
    (16, 29), (17, 24), (18, 21), (19, 20), (22, 23), (25, 28), (26, 27),
    (31, 32), (33, 36), (34, 35), (37, 38), (39, 40),
)

THREE_BLOCKS = (
    -5, -20, 20, 25, -25, -28, -29, -42, -43, -24, 24, 21, -21, -4, -1, -7,
    -18, 18, 17, -17, -10, 10, 11, -11, -14, 14, 7, -46, 46, 1, 4, 43, 42,
    39, -39, -38, 38, 29, 28, 5, 6, 27, 30, 33, -33, -34, 34, 37, -37, -40,
    40, 41, 44, 3, 2, 45, -45, 8, 13, -13, -12, 12, 9, -9, -8, -2, -3, -22,
    22, 23, -23, -44, -41, -30, -27, -26, -31, -36, 36, 35, -35, -32, 32,
    31, 26, 15, -15, -16, 16, 19, -19, -6,
)


def two_blocks(order, weave):
    path = read(order)
    assert fold(path.compass)
    steps = [None, *path.charge]
    assert not check_weave(path, [(steps[i], steps[j]) for i, j in weave])
    assert all(len(children(path, i)) >= 2
               for i in path.charge if path.direction[i] > 0)
    n = path.n
    wanted = needed(path)
    assert wanted == {0, 2, 4, n-6, n-4}
    bad = fails(path, consecutive(path, wanted, 0))
    assert bad == [(n-10, n-4)]
    if n == 46:
        assert [i for i in steps[1:] if not path.desc[i]] == steps[10:38]
        assert (path.height[36], path.height[42], interior(path, 36, 42)) == (1, 0, 2)
    pairs = verify(path, wanted, 5)
    assert pairs == [(0, n-2), (2, n-4), (4, n-6)]
    print(f"Width {n}. Cut 0 fails at {bad}. Cut 5 gives {pairs}.")


# This signed order defeats every common cut. Its perfect matching
# below uses the zero-based physical step numbers throughout.
ORDER_136 = (
    -17, -16, -5, -4, -1, -19, -14, -7, -80, -59, -56, 56, 107, -107, -104,
    -101, -110, 110, 53, -53, -62, -77, -10, -11, -34, 34, 35, -35, -38, 38,
    11, 10, 125, -125, -86, -89, -122, 122, 41, -41, -74, -65, -50, 50, 113,
    -113, -98, -95, -116, 116, 47, -47, -68, -71, -44, 44, 119, -119, -92,
    92, 71, 68, 95, 98, 65, 74, 89, 86, 77, 62, 101, 104, 59, 80, 83, -83,
    -128, 128, 7, 14, 31, -31, -30, 30, 29, -29, -22, 22, 19, -136, 136, 1,
    4, 133, -133, -132, 132, 5, 16, 25, -25, -24, 24, 17, 18, 23, -23, -26,
    26, 27, -27, -28, 28, 15, 6, 131, -131, -134, 134, 3, 2, 135, -135, 20,
    21, -21, -32, 32, 13, 8, 127, -127, -84, 84, 79, 60, 103, 102, 61, 78,
    85, 90, 73, 66, 97, 96, 67, 72, 91, -91, -120, 120, 43, -43, -72, -67,
    -48, 48, 115, -115, -96, -97, -114, 114, 49, -49, -66, -73, -42, 42,
    121, -121, -90, -85, -126, 126, 9, 12, 37, -37, -36, 36, 33, -33, -12,
    -9, -78, -61, -54, 54, 109, -109, -102, -103, -108, 108, 55, -55, -60,
    -79, -8, -13, -20, -2, -3, -130, 130, 129, -129, -82, 82, 81, 58, 105,
    100, 63, 76, 87, 88, 75, 64, 99, 94, 69, 70, 93, -93, -118, 118, 45,
    -45, -70, -69, -46, 46, 117, -117, -94, -99, -112, 112, 51, -51, -64,
    -75, -40, 40, 123, -123, -88, -87, -124, 124, 39, -39, -76, -63, -52,
    52, 111, -111, -100, -105, -106, 106, 57, -57, -58, -81, -6, -15, -18,
)
PERFECT_136 = (
    (0, 22), (2, 4), (5, 21), (6, 8), (10, 20), (12, 18), (13, 17),
    (14, 16), (23, 38), (24, 25), (26, 33), (27, 28), (29, 32), (30, 31),
    (34, 37), (35, 36), (39, 80), (40, 43), (41, 42), (44, 49), (45, 48),
    (46, 47), (50, 79), (51, 78), (52, 53), (54, 70), (55, 69), (57, 61),
    (58, 60), (63, 67), (64, 66), (72, 76), (73, 75), (81, 84), (82, 83),
    (85, 104), (87, 103), (88, 102), (90, 94), (91, 93), (96, 100),
    (97, 99), (105, 110), (106, 109), (107, 108), (111, 116), (112, 115),
    (113, 114), (117, 120), (118, 119), (121, 122), (123, 128), (124, 127),
    (125, 126), (129, 130), (131, 134), (132, 133),
)


def no_common_cut():
    p = read(ORDER_136)
    assert len(p.charge) == 114 and len(p.bits) == 406
    assert all(len(children(p, i)) >= 2
               for i in p.charge if p.direction[i] > 0)
    wanted = needed(p)
    assert len(wanted) == 41
    steps = [14, 8, 58, 67, 93]
    assert [wind(p, i, x) for i, x in zip(steps, [1, 14, 9, 58, 68])] == [1, 1, -1, -1, -1]
    assert set(steps) <= wanted and p.direction[93] == 1
    assert children(p, 93) == {45, 67, 115}
    assert [(p.charge[i], p.height[i]) for i in (45, 67, 93, 115)] == [
        (1, 1), (-1, 3), (1, 2), (-1, 1)]
    assert (interior(p, 67, 93), interior(p, 93, 115)) == (-2, 2)
    for pivot in range(p.n):
        pairs = consecutive(p, wanted, pivot)
        assert any(93 in pair for pair in fails(p, pairs))
    assert 69 in children(p, 67) and 91 in children(p, 69)
    assert len(PERFECT_136) == 57 and (91, 93) in PERFECT_136
    assert not check_weave(p, PERFECT_136)
    pairs, log = trace(p)
    assert len(pairs) == 22 and (91, 93) in pairs and len(log) == 32
    print("Width 136. All 136 cuts fail. The weave and the return trace pair 91 with 93.")


def replay():
    no_common_cut()
    two_blocks(ORDER_32, WEAVE_32)
    two_blocks(ORDER_46, WEAVE_46)
    third = read(THREE_BLOCKS)
    assert fold(third.compass)
    assert all(len(children(third, i)) >= 2
               for i in third.charge if third.direction[i] > 0)
    assert needed(third) == {0, 2, 4, 26, 28, 40, 42}
    assert verify(third, needed(third), 5) == [(0, 44), (2, 42), (4, 26), (28, 36)]
    print("The second width-46 order has a least closed set in three blocks.")
    for path in (read(ORDER), check_charge(), read(ORDER_54), read(ORDER_56),
                 read(insert_copy())):
        wanted = needed(path)
        pivot = 30 if path.n == 36 else 0
        if pivot:
            assert fails(path, consecutive(path, wanted, 0)) == [(9, 19)]
        pairs = verify(path, wanted, pivot)
        if path.n == 278:
            assert wanted == {0, 2, 4} and pairs == [(0, 276), (2, 4)]
        print(f"Width {path.n}. Required steps {sorted(wanted)}. Cut {pivot} gives {pairs}.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    replay()
