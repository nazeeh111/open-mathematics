"""Construct and verify prescribed facet-to-facet paths on integer bipyramids.

Run this file with Python 3 for exhaustive fixture checks. Vertex labels are
indices into points. Supply the rim in cyclic order and the two poles first.
"""
from collections import Counter
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "hard-search"))
from verify import check


def facets(poles, rim):
    return [frozenset((p, a, b)) for p in poles for a, b in zip(rim, rim[1:] + rim[:1])]


def arc(cycle, start, finish):
    """Visit a cyclic list from start to finish, both included."""
    i = cycle.index(start)
    rotated = cycle[i:] + cycle[:i]
    return rotated[:rotated.index(finish) + 1]


def open_cycle(cycle, start, finish):
    for order in (cycle, cycle[::-1]):
        part = arc(order, start, finish)
        if len(part) == len(cycle):
            return part
    raise ValueError("cycle endpoints must be consecutive")


def sweep(triangles, poles, start):
    order = [start, next(p for p in poles if p != start)]
    cells = []
    for tri in triangles:
        cells.extend(tri | {p} for p in order)
        order.reverse()
    return cells


def fixed_axis(points, poles, rim, first, last):
    p, q = poles
    e, f = first.difference(poles), last.difference(poles)
    start, finish = next(iter(first - e)), next(iter(last - f))
    edges = [frozenset(pair) for pair in zip(rim, rim[1:] + rim[:1])]
    k = edges.index(e)
    rim = rim[k:] + rim[:k]
    if e == f:
        fan = [frozenset((rim[0], a, b)) for a, b in zip(rim[1:], rim[2:])]
        return ([tri | {start} for tri in fan] + [tri | {finish} for tri in fan[::-1]], "rim fan")
    if e & f:
        return ([edge.union(poles) for edge in open_cycle(edges, e, f)], "pole fan")

    h = next(i for i in range(len(rim) - 1) if frozenset(rim[i:i+2]) == f)
    a = rim[1:h+1]
    b = [rim[0]] + rim[h+1:][::-1]
    s, t = len(a)-1, len(b)-1

    def side(u, v):
        # Oriented area in projection along pq, up to a common factor.
        x, y, z = [[c-d for c,d in zip(points[w], points[p])] for w in (q,u,v)]
        return (x[0]*(y[1]*z[2]-y[2]*z[1]) - x[1]*(y[0]*z[2]-y[2]*z[0])
                + x[2]*(y[0]*z[1]-y[1]*z[0]))

    blocked = {(i,j) for i in range(s+1) for j in range(t+1) if side(a[i], b[j]) == 0}
    straight = next(((i,j) for i,j in sorted(blocked) if 0<i<s or 0<j<t), None)
    # Coordinates of grid steps: 0 advances a, 1 advances b.
    if straight is not None:
        i, j = straight
        if 0 < i < s:
            steps = [1]*j + [0]*s + [1]*(t-j)
        else:
            steps = [0]*i + [1]*t + [0]*(s-i)
    elif s >= 2:
        steps = [0] + [1]*t + [0]*(s-1)
    elif t >= 2:
        steps = [1] + [0]*s + [1]*(t-1)
    elif (1,0) not in blocked:
        steps = [0,1]
    elif (0,1) not in blocked:
        steps = [1,0]
    else:
        return None

    pos = [0,0]
    chords = [e]
    for d in steps:
        pos[d] += 1
        chords.append(frozenset((a[pos[0]], b[pos[1]])))
    tris = [old | new for old,new in zip(chords,chords[1:])]
    if straight is None:
        def contains_origin(tri):
            u,v,w = tri
            signs = [side(u,v), side(v,w), side(w,u)]
            return min(signs) > 0 or max(signs) < 0

        left = next(k for k,tri in enumerate(tris) if contains_origin(tri))
        right = left+1
    else:
        i,j = straight
        k = chords.index(frozenset((a[i],b[j])))
        left,right = k-1,k+1
    region = set().union(*tris[left:right])
    vertices = [v for v in rim if v in region]
    perimeter = [frozenset(edge) for edge in zip(vertices, vertices[1:] + vertices[:1])]
    middle = [edge.union(poles) for edge in open_cycle(perimeter, chords[left], chords[right])]
    return (sweep(tris[:left], poles, start) + middle
            + sweep(tris[right:][::-1], poles, finish)[::-1], f"{len(middle)}-cell cavity")


def route(points, poles, rim, first, last):
    """Return (ordered tetrahedra, method), or None for an impossible pair."""
    axes = [(poles, rim)]
    if len(rim) == 4:
        for i in (0,1):
            axes.append(((rim[i],rim[i+2]), [poles[0],rim[i+1],poles[1],rim[(i+3)%4]]))
    for axis, cycle in axes:
        witness = fixed_axis(points, axis, cycle, first, last)
        if witness is not None:
            cells, method = witness
            return cells, method if axis == poles else method + " (changed poles)"
    return None


def test_fixture(name, rim_points):
    points = [(0,0,-20), (0,0,20), *rim_points]
    poles, rim = (0,1), list(range(2,len(points)))
    boundary = facets(poles, rim)
    counts = Counter()
    for first,last in combinations(boundary,2):
        result = route(points, poles, rim, first, last)
        if name == "concurrent octahedron" and first.isdisjoint(last):
            if result is not None:
                raise AssertionError("opposite ports in concurrent octahedron")
            counts["impossible"] += 1
            continue
        if result is None:
            raise AssertionError((name, first, last))
        cells, method = result
        if not (first <= cells[0] and last <= cells[-1]):
            raise AssertionError("missing prescribed contact")
        check(points, boundary, cells)
        counts[method] += 1
    if name == "pentagon" and not counts["4-cell cavity"]:
        raise AssertionError("missing quadrilateral cavity test")
    if name == "skew octahedron" and not any("changed poles" in m for m in counts):
        raise AssertionError("missing pole reassignment test")
    print(name, dict(sorted(counts.items())))


if __name__ == "__main__":
    test_fixture("triangle", [(4,0,0),(-2,4,0),(-2,-4,0)])
    test_fixture("concurrent octahedron", [(4,0,0),(0,4,0),(-4,0,0),(0,-4,0)])
    test_fixture("skew octahedron", [(4,0,1),(0,4,-1),(-4,0,1),(0,-4,-1)])
    test_fixture("pentagon", [(6,0,0),(2,5,1),(-6,0,0),(-3,-5,1),(3,-5,-1)])
    test_fixture("hexagon", [(6,0,1),(3,5,0),(-3,5,-1),(-6,0,0),(-3,-5,1),(3,-5,-1)])
