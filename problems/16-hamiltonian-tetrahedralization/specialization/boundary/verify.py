"""Exact check of a boundary sliver on the interval 0 < t <= 1."""
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "obstruction"))
from enumerate import complex_data, orient

ORDER = "cdxyabh"
LIMIT = ("abch", "abcd", "acdx", "bcdy")
PERTURBED = ("abch", "abcd", "acdx", "cdxy", "bcdy")
ALTERNATE = ("acdx", "acdy", "abdy", "abcy", "abch")


def points(t):
    return dict(c=(0,0,0), d=(0,8,0), x=(-6,2,-t), y=(8,4,0),
                a=(-2,2,6), b=(4,2,8), h=(0,1,4))


def det(pts, labels):
    return orient(*(pts[v] for v in labels))


def hull(pts):
    faces = set()
    for tri in combinations(ORDER,3):
        heights = {v:det(pts, (*tri,v)) for v in ORDER}
        if min(heights.values()) == 0 or max(heights.values()) == 0:
            faces.add(frozenset(v for v,h in heights.items() if h == 0))
    # The only possible polygonal facet in this example contains c.
    assert all(len(f) == 3 or 'c' in f for f in faces)
    volume = sum(abs(det(pts, ('c', *sorted(f)))) for f in faces if 'c' not in f)
    return faces, volume


def is_path(cells):
    sets = list(map(frozenset,cells))
    return len(set(sets)) == len(sets) and all(len(a & b) == 3 for a,b in zip(sets,sets[1:]))


def check_tilings(pts, *families):
    faces, volume = hull(pts)
    assert set.union(*map(set,faces)) == set(ORDER)
    tets, neighbors, _, _ = complex_data([pts[v] for v in ORDER])
    index = {frozenset(ORDER[i] for i in t):j for j,t in enumerate(tets)}
    for family in families:
        indices = [index[frozenset(t)] for t in family]
        assert all(j in neighbors[i] for i,j in combinations(indices,2))
        assert sum(abs(det(pts,t)) for t in family) == volume
    return faces, volume


def main():
    p0, p1 = points(0), points(1)
    flat = []
    for subset in combinations(ORDER,4):
        left, right = det(p0,subset), det(p1,subset)
        if left == 0:
            flat.append(frozenset(subset))
            assert right != 0
        else:
            assert left*right > 0
    assert flat == [frozenset("cdxy")]
    f0,v0 = check_tilings(p0, LIMIT, ALTERNATE)
    f1,v1 = check_tilings(p1, PERTURBED)
    assert f0 - f1 == {frozenset("cdxy")} and f1 - f0 == set(map(frozenset,("cxy","dxy")))
    assert is_path(PERTURBED) and is_path(ALTERNATE)
    dual = {t:sorted(s for s in LIMIT if len(set(s) & set(t)) == 3) for t in LIMIT}
    assert set(dual['abcd']) == set(LIMIT)-{'abcd'}
    assert all(dual[t] == ['abcd'] for t in LIMIT if t != 'abcd')
    print("Only limiting flat quadruple: cdxy; all other determinants retain sign.")
    print("Normalized endpoint hull volumes:", v0, v1)
    print("Positive-parameter path:", " ".join(PERTURBED))
    print("Limiting dual:", dual)
    print("Alternative path at zero:", " ".join(ALTERNATE))


if __name__ == "__main__":
    main()
