"""Choose a tree mesh by dynamic programming on oriented full sections."""

from functools import lru_cache
from itertools import combinations

from geometry import det, sign


def optimal(P, wall, marks):
    """Maximize the number of 2+2 cuts, then the number of nontrivial cuts.

    Return None if no tree tetrahedralization exists. A subproblem is the
    portion of the original solid on a specified side of an oriented triangle.
    """
    n = len(P)
    common = {frozenset(e) for f in wall for e in combinations(f, 2)}

    @lru_cache(None)
    def sides(f):
        return tuple(sign(det(P, *f, i)) for i in range(n))

    def value(f, d):
        h = sides(f)
        # Each true marked triangle is entirely on one side of an internal cut.
        signs = [{h[i] for i in g} - {0} for g in marks]
        assert all(len(row) == 1 for row in signs)
        k = sum(d in row for row in signs)
        return int(k == 2), int(0 < k < 4)

    @lru_cache(None)
    def solve(f, d):
        H = sides(f)
        if d not in H:
            return 0, 0, ()
        best = None
        for u in range(n):
            if H[u] != d or any(frozenset((u, i)) not in common for i in f):
                continue
            t = tuple(sorted((*f, u)))
            secondary = primary = 0
            cells = [t]
            for v in f:
                g = tuple(i for i in t if i != v)
                e = -sides(g)[v]
                result = solve(g, e)
                if result is None:
                    break
                a, b, children = result
                if children:
                    j, k = value(g, e)
                    primary += a + j
                    secondary += b + k
                    cells.extend(children)
            else:
                answer = (primary, secondary, tuple(cells))
                if best is None or answer[:2] > best[:2]:
                    best = answer
        return best

    root = min(marks)
    (d,) = set(sides(root)) - {0}
    result = solve(root, d)
    if result is None:
        return None
    a, b, tree = result
    assert 0 <= a <= b < n - 3
    assert len(tree) == len(set(tree)) == n - 3
    return tree
