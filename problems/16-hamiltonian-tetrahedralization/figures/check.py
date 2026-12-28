"""Check the five-point exchange and the rim counts in the reader's guide."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
import runpy

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

def exchange():
    pts = dict(p=(0, 2, 0), a=(-2, -1, 0), b=(2, -1, 0),
               c=(0, 0, 2), d=(0, 0, -2))
    before = ["pabc", "pabd"]
    after = ["pacd", "abcd", "pbcd"]

    def determinant(f):
        u, v, w, x = [pts[t] for t in f]
        (a, b, c), (d, e, g), (h, i, j) = [
            [r - s for r, s in zip(pt, x)] for pt in (u, v, w)]
        return a*(e*j - g*i) - b*(d*j - g*h) + c*(d*i - e*h)

    def mean(f):
        return tuple(Q(sum(pts[t][i] for t in f), len(f)) for i in range(3))

    def surface(cells):
        incidence = Counter(frozenset(f) for t in cells for f in combinations(t, 3))
        return {f for f, n in incidence.items() if n == 1}

    assert mean("pab") == mean("cd") == (0, 0, 0)
    assert [abs(determinant(t)) for t in before] == [24, 24]
    assert [abs(determinant(t)) for t in after] == [16, 16, 16]
    assert len(surface(before)) == 6 and surface(before) == surface(after)
    for mesh in (before, after):
        for l, r in combinations(mesh, 2):
            joint = set(l) & set(r)
            assert len(joint) == 3
            q, = set(l) - joint
            s, = set(r) - joint
            f = "".join(sorted(joint))
            assert determinant(f+q)*determinant(f+s) < 0
    for f, j in [("pac", 0), ("pbc", 2)]:
        assert set(f) <= set(before[0]) and set(f) <= set(after[j])
    print("The two contacts move to opposite ends. Both sixfold volumes are 48.")

def octagon(odd):
    # The side color changes at exactly the even-degree rim sites of the sphere.
    color = 0
    counts = [0, 0]
    for j in range(8):
        color ^= int(j not in odd)
        counts[color] += 1
    assert color == 0
    s, t = sorted(counts, reverse=True)
    return s, t, s+2*t

def rims():
    assert octagon(set(range(2, 8))) == (7, 1, 9)
    assert octagon({1, 2, 3, 5, 6, 7}) == (4, 4, 12)
    print("The octagons give rim lengths 9 and 12.")
    # Reconstruct the two integer hulls and the nonagon example directly.
    check = runpy.run_path(str(Path(__file__).resolve().parents[1] / "nine" / "hulls.py"))
    for flag in (False, True):
        hull = check["generate"](4, flag)
        check["verify"](hull)
        if not flag:
            check["spread_example"](hull)

if __name__ == "__main__":
    exchange()
    rims()
