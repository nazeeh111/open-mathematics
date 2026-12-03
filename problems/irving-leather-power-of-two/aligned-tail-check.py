"""Check alignment and local support implications on every window of 30 XOR orders."""

from collections import Counter
from itertools import permutations


def xor_rotations(order):
    moves = []
    for a, b in zip(order, order[1:]):
        for i in range(8):
            j = i ^ a ^ b
            if i < j:
                moves.append((1 << i) | (1 << j))
    return moves


def antichains(moves):
    lower = []
    for i, support in enumerate(moves):
        pred = 0
        for j, prior in enumerate(moves[:i]):
            if prior & support:
                pred |= lower[j] | (1 << j)
        lower.append(pred)
    upper = [
        sum(1 << j for j, pred in enumerate(lower) if pred >> i & 1)
        for i in range(len(moves))
    ]
    result = []

    def extend(men, selected, head, tail):
        if men == 255:
            result.append((selected, head, tail))
            return
        first = (255 ^ men) & -(255 ^ men)
        for i, actors in enumerate(moves):
            if actors & first and not actors & men and not (head | tail) >> i & 1:
                extend(
                    men | actors, selected | (1 << i), head | lower[i], tail | upper[i]
                )

    extend(0, 0, 0, 0)
    return result


def main():
    windows = orientations = 0
    gaps = Counter()
    for tail in permutations(range(1, 8)):
        if tail[:2] != (1, 2) or next(x for x in tail if x > 3) != 4:
            continue
        moves = xor_rotations((0, *tail))
        cuts = antichains(moves)
        for end in range(1, len(moves) + 1):
            for start in range(end):
                window = (1 << end) - (1 << start)
                available = [
                    (cut, pre & window, post & window)
                    for cut, pre, post in cuts
                    if cut & ~window == 0
                ]
                if not available:
                    continue
                windows += 1
                # Every exchange here has length two.
                half = max(min(a.bit_count(), b.bit_count()) for _, a, b in available)
                for reverse in (False, True):
                    oriented = [
                        (cut, b, a) if reverse else (cut, a, b)
                        for cut, a, b in available
                    ]
                    earliest = min(oriented, key=lambda entry: entry[1].bit_count())
                    A, P, Q = earliest
                    for B, prior, later in oriented:
                        if prior.bit_count() != half or later.bit_count() < half:
                            continue
                        orientations += 1
                        h = 2 * P.bit_count()
                        s = 2 * half
                        gap = s - h
                        gaps[gap] += 1
                        assert P & ~prior == 0 and A & ~(prior | B) == 0
                        assert gap not in (1, 2, 3, 5, 7)
                        if gap in (4, 6):
                            assert (A ^ B).bit_count() == gap
                            assert prior == (P | (A & ~B))
                        if h + 8 > s:
                            for cut, _, post in oriented:
                                if not cut & ~Q:
                                    assert 2 * post.bit_count() <= s
    print("windows with four-cuts", windows)
    print("most-balanced orientations checked", orientations)
    print("shifts and frequencies", sorted(gaps.items()))


if __name__ == "__main__":
    main()
