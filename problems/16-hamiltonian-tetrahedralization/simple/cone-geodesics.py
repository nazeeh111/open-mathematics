"""Compare two-height sweeps and ordinary flip distances between vertex cones."""

from collections import Counter, deque
from fractions import Fraction
from itertools import combinations
from pathlib import Path
from runpy import run_path

ROOT = Path(__file__).resolve().parents[1]
facets = run_path(str(ROOT / "two_facets.py"))["facets"]
fixture = run_path(str(ROOT / "transversals/search/verify.py"))
orient = fixture["orient"]


def cone(faces, q):
    return frozenset(f | {q} for f in faces if q not in f)


def sides(points, labels):
    """The two triangulations of a uniform five-point convex circuit."""
    signs = [(-1)**i * orient(*(points[j] for j in labels if j != a))
             for i, a in enumerate(labels)]
    assert all(signs)
    regions = tuple(frozenset(frozenset(labels) - {a} for a,h in zip(labels,signs)
                              if (h > 0) == positive) for positive in [True, False])
    assert sorted(map(len, regions)) == [2,3]
    return regions


def sweep(points, faces, q, k):
    start = cone(faces,q)
    mesh = start
    thresholds = []
    for f in faces:
        if q in f or k in f:
            continue
        coords = [points[j] for j in sorted(f)]
        thresholds.append((Fraction(orient(*coords,points[k]), orient(*coords,points[q])), sorted(f)))
    prev = None
    batch = set()
    for ratio, f in sorted(thresholds):
        if ratio != prev:
            batch.clear()
            prev = ratio
        a,b = sides(points, sorted([*f,q,k]))
        if b <= mesh:
            a,b = b,a
        assert a <= mesh and mesh.isdisjoint(b) and batch.isdisjoint(a|b)
        batch.update(a|b)
        mesh = (mesh - a) | b
    assert mesh == cone(faces,k)
    return len(thresholds)


def independent_distances(points, start):
    """Enumerate the entire flip-connected component, without pole weights."""
    pairs = [sides(points, labels) for labels in combinations(range(len(points)),5)]
    moves = pairs + [(b,a) for a,b in pairs]
    distance = {start:0}
    todo = deque([start])
    while todo:
        mesh = todo.popleft()
        for a,b in moves:
            if a <= mesh and mesh.isdisjoint(b):
                nxt = (mesh - a) | b
                if nxt not in distance:
                    distance[nxt] = distance[mesh]+1
                    todo.append(nxt)
    return distance


def check(points, bfs):
    faces = facets(points)
    lengths = Counter()
    for q in range(len(points)):
        start = cone(faces,q)
        if bfs:
            distance = independent_distances(points,start)
        for k in range(q+1,len(points)):
            moves = sweep(points,faces,q,k)
            if bfs:
                assert moves == distance[cone(faces,k)]
            lengths[moves] += 1
    print(len(points), "vertices; flip distances and numbers of apex pairs:", sorted(lengths.items()))
    if bfs:
        print("Meshes in the independently enumerated component:",len(distance))


if __name__ == "__main__":
    check([(i,i*i,i**3) for i in range(8)],True)
    check(fixture["POINTS"],False)
