"""Check the 157-cell certificate using only the boundary face list."""
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent


def check(condition, why):
    if not condition:
        raise ValueError(why)


def cone_apex(cells, facets):
    for a in sorted(frozenset.union(*facets)):
        if cells == {f | {a} for f in facets if a not in f}:
            return a
    raise ValueError("piece is not a complete cone triangulation")


def verify():
    boundary = json.loads((HERE.parent/'hard-instance/polytope.json').read_text())['facets']
    boundary = list(map(frozenset, boundary))
    path = list(map(frozenset, json.loads((HERE/'cycle.json').read_text())))
    cells = set(path)
    check(len(path) == len(cells) == 157, "wrong cell count")
    check(all(len(s) == 4 for s in path), "invalid tetrahedron")
    check(all(len(s & t) == 3 for s, t in zip(path, path[1:] + path[:1])), "broken cycle")
    # In the declared boundary order each collar is followed by its 37-facet patch.
    host_facets = set(boundary)
    regions = []
    for k in range(4):
        patch = set(boundary[41*k+4:41*k+41])
        border = set()
        for f in patch:
            for v in f:
                border.symmetric_difference_update([f - {v}])
        seam = frozenset.union(*border)
        check(len(seam) == len(border) == 3, "patch does not have triangular border")
        host_facets.difference_update(patch)
        host_facets.add(seam)
        inside = frozenset.union(*patch) - seam
        regions.append((seam, inside, patch | {seam}))
    for i, (seam, inside, _) in enumerate(regions):
        check(all(not ((seam | inside) & (s | u)) for s,u,_ in regions[:i]),
              "overlapping attachments")
        mixed = {c for c in cells if c & inside and c - inside - seam}
        check(len(mixed) == 3, "flip needs three mixed cells")
        tips = frozenset.intersection(*mixed)
        check(len(tips) == 2 and not (tips & seam) and len(tips & inside) == 1,
              "incorrect opposite vertices")
        check(mixed == {tips | (seam - {i}) for i in seam}, "incomplete flip")
        cells.difference_update(mixed)
        cells.update(seam | {p} for p in tips)
    for seam, inside, facets in regions:
        piece = {c for c in cells if c <= seam | inside}
        print("piece apex", cone_apex(piece, facets))
        cells.difference_update(piece)
    print("host apex", cone_apex(cells, host_facets))
    print("verified four inverse flips and a 157-cell Hamiltonian cycle")


if __name__ == '__main__':
    verify()
