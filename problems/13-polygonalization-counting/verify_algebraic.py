"""Check the concrete crossing-signature and exact turning witnesses."""

from itertools import combinations, pairwise

from count import crosses, orientation


POINTS = ((4, 2), (9, 3), (2, 9), (5, 1), (1, 0))
SIMPLE = (0, 1, 2, 4, 3)
CROSSING = (0, 1, 4, 3, 2)
STRAIGHT_SUPPORT = (0b0000, 0b1010, 0b0101)


def turning_number(points, edges):
    directions = [
        (points[b][0] - points[a][0], points[b][1] - points[a][1])
        for a, b in edges
    ]
    assert all(y for _, y in directions)
    turns = 0
    for (x, y), (next_x, next_y) in pairwise(directions + directions[:1]):
        determinant = x * next_y - y * next_x
        assert determinant
        # The shorter arc crosses the positive x ray when its y components
        # have opposite signs and its orientation agrees with that crossing.
        turns += int(y < 0 < next_y and determinant > 0)
        turns -= int(next_y < 0 < y and determinant < 0)
    return turns


def verify():
    all_bits = 0b1111
    for flip in range(16):
        support = {word ^ flip for word in STRAIGHT_SUPPORT}
        assert len({word.bit_count() % 2 for word in support}) == 1
        complementary_pairs = {
            frozenset((word, word ^ all_bits))
            for word in support
            if word ^ all_bits in support
        }
        assert len(complementary_pairs) == 1

    assert all(orientation(*triple) for triple in combinations(POINTS, 3))
    for cycle, expected_crossings in (
        (SIMPLE, ()),
        (CROSSING, (((0, 1), (3, 2)), ((1, 4), (3, 2)))),
    ):
        edges = tuple(pairwise(cycle + cycle[:1]))
        observed = tuple(
            (edge, other) for edge, other in combinations(edges, 2)
            if crosses(POINTS, edge, other)
        )
        assert observed == expected_crossings
        assert turning_number(POINTS, edges) == 1
    print("All 16 bit-flipped supports violate their complementary-pair identity")
    print("Both cycles have turning number +1, with 0 and 2 crossings respectively")


if __name__ == "__main__":
    verify()
