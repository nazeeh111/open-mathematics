"""Exact cross-rank verifier for the eight-site candidate."""
from collections import Counter
from itertools import combinations

SITES = range(8)
PAIRS = tuple(combinations(SITES, 2))
CUTS = tuple(
    ((0, *others), tuple(i for i in SITES if i not in (0, *others)))
    for others in combinations(range(1, 8), 3)
)
BINARY = tuple(int(i // 4 == j // 4 or j == i + 4) for i, j in PAIRS)
TERNARY = (
    2, 2, 1, 2, 0, 0, 0,
    1, 2, 0, 2, 0, 0,
    2, 0, 0, 2, 0,
    0, 0, 0, 2,
    1, 2, 2,
    2, 2,
    1,
)
TERNARY_LOWER_PURITY = (
    1, 0, 0, 2, 2, 0, 0,
    0, 2, 0, 1, 1, 2,
    0, 2, 1, 0, 2,
    0, 1, 2, 2,
    2, 1, 0,
    1, 1,
    0,
)



def cross_rank(weights, cut, prime):
    edges = {edge: weight for edge, weight in zip(PAIRS, weights)}
    left, right = cut
    matrix = [[edges[tuple(sorted((i, j)))] for j in right] for i in left]
    rank = 0
    for col in range(4):
        pivot = next((i for i in range(rank, 4) if matrix[i][col] % prime), None)
        if pivot is None:
            continue
        matrix[pivot], matrix[rank] = matrix[rank], matrix[pivot]
        scale = pow(matrix[rank][col], -1, prime)
        matrix[rank] = [entry * scale % prime for entry in matrix[rank]]
        for i in range(rank + 1, 4):
            scale = matrix[i][col]
            matrix[i] = [(a - scale * b) % prime for a, b in zip(matrix[i], matrix[rank])]
        rank += 1
    return rank


def main():
    histogram = Counter()
    for cut in CUTS:
        binary_rank = cross_rank(BINARY, cut, 2)
        ternary_rank = cross_rank(TERNARY, cut, 3)
        histogram[binary_rank, ternary_rank] += 1
        if min(binary_rank, ternary_rank) < 4:
            print(cut[0], binary_rank, ternary_rank)
    assert histogram == {(4, 4): 28, (3, 4): 4, (2, 2): 3}
    print(dict(sorted(histogram.items())))

    second_histogram = Counter(
        (cross_rank(BINARY, cut, 2), cross_rank(TERNARY_LOWER_PURITY, cut, 3))
        for cut in CUTS
    )
    assert second_histogram == {(4, 4): 28, (3, 4): 3, (2, 4): 2, (3, 2): 1, (2, 2): 1}
    print("Lower-purity variant", dict(sorted(second_histogram.items())))


if __name__ == "__main__":
    main()
