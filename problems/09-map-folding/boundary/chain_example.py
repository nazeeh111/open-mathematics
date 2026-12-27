"""A nonzero-side visit below a terminal need not work.

The 38-column order comes from a fresh review of the two-gap argument.
We reconstruct its edge labels and compare both restrictions of each
visit. All steps and ranks are zero-based. The fold itself has a weave.
"""
from itertools import pairwise

from cancellation import check_weave, restriction, substitute
from excursions import children
from flat import fold
from interiors import active, interior, lift_interior
from shortcuts import Path, physical

ROWS = [
    [27, 36, 16, 47, 46, 17, 35, 28, 24, 39, 60, 3, 73, 70, 6, 57, 52, 11, 65,
     64, 12, 51, 58, 5, 71, 72, 4, 59, 40, 23, 29, 34, 18, 45, 48, 15, 37, 26],
    [0, 67, 9, 54, 55, 8, 68, 75, 1, 62, 61, 2, 74, 69, 7, 56, 53, 10, 66,
     63, 13, 50, 43, 20, 32, 31, 21, 42, 41, 22, 30, 33, 19, 44, 49, 14, 38, 25],
]
BITS = ("01010101101010010111101010000000101010000010111101000000"
        "10100000001010101001110001111000111000111000111001110000")
MATCHING = [
    (0, 12), (1, 11), (2, 10), (4, 8), (5, 7), (13, 18), (14, 17), (15, 16),
    (19, 23), (20, 22), (25, 36), (26, 29), (27, 28), (30, 35), (31, 34), (32, 33),
]


def wind(path, h, cut):
    return path.direction[h]*path.charge[h]*path.crossing(h, cut)


def visit_tests(path):
    """Test every visit between child leaves on both arms of every twig."""
    twigs = [p for p, below in path.desc.items()
             if below and all(not path.desc[h] for h in below)]
    for p in twigs:
        for i, j in pairwise(sorted(path.desc[p] | {p})):
            if i == p or j == p:
                continue
            rows = [row[:i+1] + row[j+1:] for row in path.rows]
            if not physical(rows):
                continue
            outer = Path(rows, path.direction[0])
            outer.check_core()
            block, _, residues = restriction(path, i, j)
            short, inside, full = interior(path, i, j)
            assert full == (not residues)
            assert sum(block.charge.values()) == outer.charge[i]
            side = wind(path, p, i+1) != 0
            for h in path.charge:
                if i < h < j:
                    a = wind(path, h, i)
                    d = path.direction[h]*path.charge[h]*path.charge[i]*(p in path.desc[h])
                    assert [wind(path, h, x) for x in (i, i+1, j, j+1)] == [a, a+d, a+d, a]
            if full:
                substitute(path, i, j, block, outer)
            if inside:
                lift_interior(path, i, j, short, outer)
            yield p, i, j, side, full, inside


def replay():
    assert sorted(ROWS[0] + ROWS[1]) == list(range(76))
    path = Path(ROWS, 1)
    assert path.bits == BITS and len(path.bits) == 3*path.n-2
    assert path.compass == 'NNNWNNWNNENNNSSSNNNSSWSSWSSSNNSSSNNNN'
    path.check_core()
    assert not check_weave(path, MATCHING)
    assert all(len(children(path, h)) >= 2 for h in path.charge if path.direction[h] > 0)
    assert not path.desc[36]
    assert {p: children(path, p) for p in path.desc[0] | {0} if path.desc[p]} == {
        0: {8, 36}, 8: {10, 26, 28}, 26: {22}, 22: {4, 14, 32}, 4: {2}, 2: {16, 20, 34},
    }
    assert {wind(path, 0, c) for c in range(1, 37)} == {1, 2}
    assert path.desc[23] == {1, 5, 13, 17, 19, 31, 35}
    assert [wind(path, 23, c) for c in (20, 21, 34, 35)] == [-1]*4
    visits = list(visit_tests(path))
    assert visits == [
        (1, 17, 19, False, True, True), (1, 19, 35, True, True, False),
        (2, 16, 20, False, True, True), (2, 20, 34, True, False, False),
    ]
    for start, stop in [(20, 36), (21, 35)]:
        section = Path([row[start:stop] for row in ROWS], -1)
        assert not active(section)
        # These two positive steps each need a partner. There is no later
        # height 3, and at most one earlier height 1 to share between them.
        heights = {h+start: section.height[h] for h in section.charge}
        assert heights[22] == heights[23] == 2
        assert all(v != 3 for k, v in heights.items() if k > 22)
        assert sum(v == 1 for k, v in heights.items() if k < 23) <= 1
    print('Verified the 112 labels, all pages, and a 16-pair weave.', flush=True)
    for row in visits:
        print('Parent, leaves, nonzero side, full, interior', *row, flush=True)
    assert fold(path.compass)
    print('The interval test accepts the original word.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    replay()
