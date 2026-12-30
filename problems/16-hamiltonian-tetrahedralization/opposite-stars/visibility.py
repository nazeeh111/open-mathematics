"""Check all straight diagonals by planar intersection and winding.

This consumes the generated rows. It does not call the determinant,
interval-counting, forced-diagonal or mesh-construction routines.
"""
from fractions import Fraction
from itertools import combinations

from family import example


def orientation(p, q, r):
    return ((q[0]-p[0])*(r[1]-p[1])
            - (q[1]-p[1])*(r[0]-p[0]))


def visible(polygon):
    n = len(polygon)
    sides = [(i, (i+1) % n) for i in range(n)]
    # All later crossing tests are strict except for the half-open
    # convention on a horizontal ray used to count winding.
    assert all(orientation(*triple) for triple in combinations(polygon, 3))

    def valid(i, j):
        p, q = polygon[i], polygon[j]
        mid = tuple((a+b)/2 for a, b in zip(p, q))
        winding = 0
        for r, s in sides:
            a, b = polygon[r], polygon[s]
            if i not in (r, s) and j not in (r, s):
                if (orientation(p, q, a)*orientation(p, q, b) < 0 and
                        orientation(a, b, p)*orientation(a, b, q) < 0):
                    return False
            if a[1] <= mid[1] < b[1] and orientation(a, b, mid) > 0:
                winding += 1
            if b[1] <= mid[1] < a[1] and orientation(a, b, mid) < 0:
                winding -= 1
        return winding == 1

    possible = {(i, j) for i, j in combinations(range(n), 2)
                if 1 < j-i < n-1}
    return {e for e in possible if valid(*e)}


def predicted(k, extra):
    # Use zero-based rim indices here, independent of the two pole labels.
    d = extra+2
    cuts = {(0, i) for i in range(2, d+1)}
    choices = set()
    for j in range(1, k+1):
        previous = d+3*(j-1)
        b, a = previous+1, previous+3
        cuts.add((b, a))
        if j < k:
            cuts.add((0, a))
        choices.update(((0, b), (previous, a)))
    assert len(cuts) == 2*k+extra and len(choices) == 2*k
    return cuts | choices


def check(k, extra):
    rows = example(k, extra)[2:]
    n = len(rows)
    px = [(Fraction(u, h), Fraction(v, h)) for u, v, h, g in rows]
    py = [(Fraction(u, g), Fraction(v, g)) for u, v, h, g in rows]
    left, right = visible(px), visible(py)
    assert left == predicted(k, extra)
    assert len(right) == n*(n-3)//2
    return n, len(left), len(right)


if __name__ == "__main__":
    print("rim  diagonals at x  diagonals at y")
    for k in range(1, 5):
        for extra in range(3):
            print(*check(k, extra), flush=True)
