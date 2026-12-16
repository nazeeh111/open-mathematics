"""Exact two-neighbor test, including a coplanar rim and both signs of the flip."""

from collections import defaultdict
from itertools import combinations, product

from geometry import det, facets, initial, outer, pattern, sign
from obstruction import augmented, cycle, fillings


def test(height):
    # Core 0123, with attached tips 4 and 5 at faces 123 and 023.
    # The two poles are 2,3. The rim has order 4,1,0,5.
    P = [(4, 1, 0), (4, -1, height), (0, 0, 10), (0, 0, -10),
         (2, -2, 0), (2, 2, 0)]
    chi = {t: sign(det(P, *t)) for t in combinations(range(6), 4)}
    bd = outer(initial(2), chi)
    assert set(bd) == facets(P)
    allowed = set(product([1, 2, 3], [0, 2, 3]))
    reached = defaultdict(int)
    count = 0
    for cells in fillings(chi, bd):
        count += 1
        assert outer(cells, chi) == bd
        for b in allowed:
            if cycle(augmented(cells, pattern(b))):
                reached[b] += 1
    blocked = allowed - reached.keys()
    assert count == (6 if height else 5)
    assert blocked == (set() if height else {(1, 0), (2, 3), (3, 2)})
    print("Rim determinant", det(P, 4, 1, 0, 5), "fillings", count,
          "blocked center words", sorted(blocked))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    for height in (0, -1, 1):
        test(height)
