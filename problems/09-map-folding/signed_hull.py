"""An exact half-integral point outside the convex hull of folds of one map."""

from fractions import Fraction
from itertools import combinations, permutations

from longitudinal_code import directed_hinges, valid_order
from orientation_profiles import encode
from signed_lp import verify_witness


def check():
    width = 7
    directions = (1, 1, 0, 0, 1, 1)
    labels = encode([c % 2 == 0 for c in range(width)], directions)
    assert labels == "00101000001001101011111011011001"

    # Twice each upper-triangular comparison, grouped by its first column.
    numerators = ((2, 2, 1, 1, 1, 2), (2, 1, 1, 1, 1), (0, 0, 1, 1),
                  (0, 1, 1), (2, 2), (2,))

    def x(a, b):
        r, i = divmod(a, width)
        s, j = divmod(b, width)
        if i == j:
            return int((r < s) == (i % 2 == 0))
        if i > j:
            return 1 - x(b, a)
        return Fraction(numerators[i][j-i-1], 2)

    verify_witness(labels, (x(a, b) for a, b in combinations(range(3 * width), 2)))
    assert x(0, 5) == Fraction(1, 2) and x(0, 6) == 1

    one_row = []
    for order in permutations(range(width)):
        rank = {v: i for i, v in enumerate(order)}
        if any((rank[i] < rank[i+1]) != d for i, d in enumerate(directions)):
            continue
        arcs = [(min(rank[c], rank[c+1]), max(rank[c], rank[c+1]), c % 2)
                for c in range(width-1)]
        if any(p == q and (a < c < b < d or c < a < d < b)
               for (a, b, p), (c, d, q) in combinations(arcs, 2)):
            continue
        assert (rank[0] < rank[5]) == (rank[0] < rank[6])
        full = [r * width + c for c in order
                for r in ((0, 1, 2) if c % 2 == 0 else (2, 1, 0))]
        assert valid_order(full, directed_hinges(width, labels))
        one_row.append(order)
    assert len(one_row) == 4
    print("Verified the half-integral point, the equality on all four row orders,"
          " and four full folding witnesses.")


if __name__ == "__main__":
    check()
