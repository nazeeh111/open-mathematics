"""Verify an ordered tetrahedralization of an explicitly simplicial integer hull."""
import argparse
from collections import Counter
from functools import lru_cache
from itertools import combinations
import json
from pathlib import Path


def require(test, message):
    if not test:
        raise ValueError(message)


def check(points, triangles, raw_cells, cycle=False):
    require(all(len(p) == 3 and all(type(t) is int for t in p) for p in points),
            "expected integer coordinates in three dimensions")
    n = len(points)
    require(n >= 4 and len({tuple(p) for p in points}) == n, "invalid vertex set")

    def simplex(row, size):
        require(len(row) == size and len(set(row)) == size and
                all(type(i) is int and 0 <= i < n for i in row), "invalid simplex")
        return tuple(sorted(row))

    @lru_cache(None)
    def det(face, vertex):
        a,b,c = (points[i] for i in face)
        d = points[vertex]
        r = [a[k]-d[k] for k in range(3)]
        s = [b[k]-d[k] for k in range(3)]
        t = [c[k]-d[k] for k in range(3)]
        return (r[0]*(s[1]*t[2]-s[2]*t[1]) - r[1]*(s[0]*t[2]-s[2]*t[0])
                + r[2]*(s[0]*t[1]-s[1]*t[0]))

    facets = {simplex(f,3) for f in triangles}
    require(len(triangles) == len(facets) == 2*n-4, "wrong facet count")
    require(set().union(*facets) == set(range(n)), "unused hull vertex")
    for f in facets:
        sides = [det(f,i) for i in range(n) if i not in f]
        require(min(sides) > 0 or max(sides) < 0, "facet lacks strict support")
    hull_volume = sum(abs(det(f,0)) for f in facets)
    cells = [simplex(t,4) for t in raw_cells]
    require(cells and len(set(cells)) == len(cells), "invalid or repeated cells")
    require(set().union(*cells) == set(range(n)), "unused cell vertex")
    face_counts = Counter(f for t in cells for f in combinations(t,3))
    require(all(count == (1 if f in facets else 2) for f,count in face_counts.items())
            and facets <= set(face_counts), "boundary or incidence mismatch")
    volumes = [abs(det(t[:3], t[3])) for t in cells]
    require(min(volumes) > 0 and sum(volumes) == hull_volume, "volume mismatch")
    for a,b in zip(cells,cells[1:]):
        require(len(set(a) & set(b)) == 3, "path adjacency failure")

    if cycle:
        require(len(cells) >= 3 and len(set(cells[0]) & set(cells[-1])) == 3,
                "cycle closure failure")

    # Inward oriented halfspaces: a point is inside the closed tet iff all
    # four values are nonnegative. Store them at all original vertices.
    halfspaces = []
    for cell in cells:
        rows = []
        for i in cell:
            f = tuple(j for j in cell if j != i)
            sign = 1 if det(f,i) > 0 else -1
            rows.append([sign*det(f,j) for j in range(n)])
        halfspaces.append(rows)

    def facet_separates(rows, outside, common):
        return any(all(row[i] == 0 for i in common) and all(row[i] < 0 for i in outside)
                   for row in rows)

    def clips_properly(a, b, rows, common):
        if a in common and b in common:
            return True
        # Clip a + u*(b-a) against all four halfspaces, in 0 ≤ u ≤ 1.
        # Endpoints of its surviving interval are rational numbers n/d, d>0.
        ln, ld, hn, hd = 0, 1, 1, 1
        for row in rows:
            x,y = row[a], row[b]
            if x < 0 and y < 0:
                return True
            if x < 0:
                num, den = -x, y-x
                if num*ld > ln*den:
                    ln,ld = num,den
            elif y < 0:
                num,den = x,x-y
                if num*hd < hn*den:
                    hn,hd = num,den
        return (ln*hd > hn*ld or (a in common and hn == 0)
                or (b in common and ln == ld))

    for i,j in combinations(range(len(cells)),2):
        a,b = cells[i], cells[j]
        common = set(a) & set(b)
        if (facet_separates(halfspaces[i], set(b)-common, common)
                or facet_separates(halfspaces[j], set(a)-common, common)):
            continue
        for cell, other in ((a,j),(b,i)):
            for x,y in combinations(cell,2):
                require(clips_properly(x,y,halfspaces[other],common),
                        f"tetrahedra {i} and {j} intersect improperly")
    return {'cycle_checked':cycle, 'vertices':n, 'facets':len(facets), 'tetrahedra':len(cells),
            'pairwise_intersections':len(cells)*(len(cells)-1)//2,
            'path_adjacencies':len(cells)-1, 'six_times_volume':hull_volume}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('polytope', type=Path)
    ap.add_argument('certificate', type=Path)
    ap.add_argument('--cycle', action='store_true', help='also verify closing adjacency')
    args = ap.parse_args()
    data = json.loads(args.polytope.read_text())
    witness = json.loads(args.certificate.read_text())
    cells = witness if isinstance(witness,list) else witness['cells_in_path_order']
    print(json.dumps(check(data['vertices'], data['facets'], cells, cycle=args.cycle),
                     sort_keys=True))


if __name__ == '__main__':
    main()
