#!/usr/bin/env python3
"""Exact H1 total persistence for filtrations through complete bipartite graphs."""

from math import comb


def optimal_prefix(left, right):
    """Grow saturated bipartite subgraphs with sides as balanced as caps permit."""
    x = y = 1
    total = 0
    while x < left or y < right:
        if x < left and (x <= y or y == right):
            block_size = y
            x += 1
        else:
            block_size = x
            y += 1
        final_betti = (x - 1) * (y - 1)
        total += block_size * final_betti - comb(block_size, 2)
    return total


def optimal_tail(left, right):
    """Return the table indexed by the sizes of the two saturated cliques."""
    scores = [[0] * (right + 1) for _ in range(left + 1)]
    for x in range(left - 1, 0, -1):
        for y in range(right - 1, 0, -1):
            grow_left = x * (left - x - 1) * (right - y)
            grow_right = y * (left - x) * (right - y - 1)
            scores[x][y] = max(
                grow_left + scores[x + 1][y],
                grow_right + scores[x][y + 1],
            )
    return scores


def pivot_scores(n):
    """Return (left size, prefix including the pivot, tail) for each split."""
    for left in range(1, n // 2 + 1):
        right = n - left
        yield left, optimal_prefix(left, right), optimal_tail(left, right)[1][1]


def main():
    for n in range(2, 13):
        rows = list(pivot_scores(n))
        totals = [prefix + tail for _, prefix, tail in rows]
        print(f"{n:2}: {totals}")
        if n < 12:
            assert max(totals) == totals[-1]
        else:
            assert rows[-2:] == [(5, 370, 150), (6, 395, 124)]
            assert max(totals) == 520
    print("Balanced n=12 tail table:")
    for row in optimal_tail(6, 6)[1:]:
        print(row[1:])


if __name__ == "__main__":
    main()
