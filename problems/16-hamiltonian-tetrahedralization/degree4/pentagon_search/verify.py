"""Eight-point convex host and all three pairings on four prescribed interfaces."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "obstruction"))
from enumerate import complex_data, orient, triangulations

VERTICES = {
    "0": (0, 0, 5), "1": (40, 0, 10), "2": (35, 21, 7), "3": (10, 25, 5),
    "4": (-14, 42, 14), "q": (39, 13, 13), "x": (0, 0, 0), "h": (36, 18, 8),
}
FIXED = frozenset(map(frozenset, ("12qh", "234q", "014q")))
OLD = ("12qh", "012q", "023q", "234q", "034q", "014q")
REPAIR = ("12qh", "12qx", "23qx", "234q", "34qx", "04qx", "01qx", "014q")
PORTS = tuple(map(frozenset, ("12q", "23q", "34q", "04q")))
PAIRINGS = ((0,1,2,3), (0,2,1,3), (0,3,1,2))


def det(vertices):
    return orient(*(VERTICES[i] for i in vertices))


def facets(labels):
    return {frozenset(f) for f in combinations(labels, 3)
            if len({det((*f,v)) > 0 for v in labels if v not in f}) == 1}


def normalized_volume(faces):
    return sum(abs(det(("0", *sorted(face)))) for face in faces)


def all_tilings(labels):
    tets, compat, interior, incidence = complex_data([VERTICES[i] for i in labels])
    for record in triangulations(compat, interior, incidence):
        yield frozenset(frozenset(labels[i] for i in tets[t]) for t in record)


def is_path(path):
    return len(set(path)) == len(path) and all(len(a & b) == 3 for a,b in zip(path,path[1:]))


def admits_pairing(cells, indices):
    start_a, end_a, start_b, end_b = [PORTS[i] for i in indices]
    for perm in permutations(cells):
        if not start_a <= perm[0] or not end_b <= perm[-1]:
            continue
        for split in range(1,len(perm)):
            left, right = perm[:split], perm[split:]
            if end_a <= left[-1] and start_b <= right[0] and is_path(left) and is_path(right):
                return True
    return False


def main():
    labels = tuple(VERTICES)
    old_labels = tuple(v for v in labels if v != 'x')
    assert all(det(t) for t in combinations(labels, 4))
    old_facets, new_facets = map(facets, (old_labels, labels))
    assert normalized_volume(facets(tuple(v for v in labels if v != "h"))) == 36848
    assert set.union(*map(set, old_facets)) == set(old_labels)
    assert set.union(*map(set, new_facets)) == set(labels)
    assert old_facets-new_facets == set(map(frozenset, ("012","023","034")))
    assert set.union(*(set(f)-{'x'} for f in new_facets if 'x' in f)) == set("01234")
    old = tuple(map(frozenset,OLD))
    assert is_path(old) and frozenset(old) in all_tilings(old_labels)

    # At z=1, q=(3,1) has barycentric weights (1/3,1/3,1/3)
    # relative to the projections (0,0), (4,0), (5,3).
    for axis in (0,1):
        def proj(v):
            return Fraction(VERTICES[v][axis], VERTICES[v][2])
        assert 3*proj("q") == sum(proj(v) for v in "012")

    repair = tuple(map(frozenset, REPAIR))
    assert is_path(repair)
    all_count, filled, found_repair = 0, set(), False
    for tets in all_tilings(labels):
        all_count += 1
        if FIXED <= tets:
            filled.add(tets-FIXED)
            found_repair |= tets == frozenset(repair)
    assert found_repair
    assert all_count == 142 and len(filled) == 8
    print("Whole convex hull triangulations:", all_count)
    print("Triangulations preserving the three outside cells:", len(filled))

    region_boundary = set(map(frozenset, (r+t for r in ("01","12","23","34","04") for t in "qx")))
    totals = [0,0,0]
    for tets in filled:
        incidence = Counter(face for t in tets for face in map(frozenset,combinations(t,3)))
        assert {f for f,k in incidence.items() if k==1} == region_boundary
        assert sum(abs(det(sorted(t))) for t in tets) == 32630
        for i,pairing in enumerate(PAIRINGS):
            totals[i] += admits_pairing(tets,pairing)
    assert totals == [0,0,1]
    print("Fillings admitting the three pairings (12-23 first, 12-34 second, 12-40 third):", totals)
    print("Old and enlarged host volumes (six times Euclidean):",
          normalized_volume(old_facets), normalized_volume(new_facets))
    print("Repaired path:", " ".join(REPAIR))


if __name__ == "__main__":
    main()
