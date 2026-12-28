"""Construct two integer hulls and verify their meshes. Uses only Python's standard library."""
from collections import defaultdict
from fractions import Fraction as F
import json
from math import gcd, lcm
from pathlib import Path
import sys


def check(ok, why):
    if not ok:
        raise ValueError(why)


def ekey(u, v):
    return tuple(sorted((u, v)))


def face_edges(f):
    a, b, c = f
    return (ekey(a, b), ekey(b, c), ekey(c, a))


def adjacency(faces):
    owners = defaultdict(list)
    for j, f in enumerate(faces):
        for e in face_edges(f):
            owners[e].append(j)
    check(all(1 <= len(a) <= 2 for a in owners.values()), "side multiplicity")
    return owners


def disk(layers, mixed):
    # Triangulate the inner nine sites by a fan and ears, with a proper black and white coloring.
    core = [(0, 1, 2), (0, 2, 4), (2, 3, 4), (0, 4, 5),
            (0, 5, 7), (5, 6, 7), (0, 7, 8)]
    triangles = [tuple(9*layers+i for i in f) for f in core]
    for h in range(layers, 0, -1):
        for i in range(9):
            u = 9*(h-1)+i
            v = 9*(h-1)+(i+1) % 9
            triangles.extend([(u, u+9, v+9), (u, v, v+9)])
    rim = list(range(9))
    if mixed:
        triangles.append((0, 1, 2))
        rim.remove(1)
    return triangles, rim


def solve(A):
    # Two right hand sides, one per projected coordinate.
    for i, row in enumerate(A):
        check(row[i], "singular Dirichlet matrix")
        A[i] = [x/row[i] for x in row]
        for j, other in enumerate(A):
            if i != j and other[i]:
                A[j] = [x-other[i]*y for x, y in zip(other, A[i])]
    return [tuple(row[-2:]) for row in A]


def realize(triangles, rim):
    polygon = [(5, 0), (4, 3), (0, 5), (-3, 4), (-5, 0),
               (-4, -3), (0, -5), (3, -4), (4, -3)]
    xy = {i:tuple(map(F, polygon[i])) for i in rim}
    owners = adjacency(triangles)
    n = 1+max(max(t) for t in triangles)
    inner = [i for i in range(n) if i not in xy]
    A = []
    for i in inner:
        nbr = {j for e in owners if i in e for j in e if i != j}
        A.append([F(len(nbr) if j == i else -int(j in nbr)) for j in inner]
                 +[sum((xy[j][d] for j in nbr if j in xy), F(0)) for d in range(2)])
    xy.update(zip(inner, solve(A)))

    def dot(plane, p):
        return plane[0]*p[0]+plane[1]*p[1]+plane[2]

    planes = {0:(F(0), F(0), F(0))}
    todo = [0]
    visited = {0}
    while todo:
        t = todo.pop()
        for u, v in face_edges(triangles[t]):
            around = owners[u, v]
            if len(around) == 1:
                continue
            k = next(j for j in around if j != t)
            (x, y), (a, b) = xy[u], xy[v]
            cross = (y-b, a-x, x*b-y*a)
            w = next(j for j in triangles[t] if j not in (u, v))
            orient = dot(cross, xy[w])
            check(orient, "flat projection")
            plane = tuple(g-(1 if orient > 0 else -1)*h for g, h in zip(planes[t], cross))
            check(plane == planes.setdefault(k, plane), "inconsistent lift")
            if k not in visited:
                visited.add(k)
                todo.append(k)
    xyz = {}
    for k, t in enumerate(triangles):
        for i in t:
            p = (*xy[i], dot(planes[k], xy[i]))
            check(p == xyz.setdefault(i, p), "height jump")
    xyz[n] = (F(0), F(0), F(10000))
    scale = lcm(*(c.denominator for v in xyz.values() for c in v))
    ints = [tuple(int(c*scale) for c in xyz[i]) for i in range(n+1)]
    factor = gcd(*(c for v in ints for c in v))
    return [tuple(c//factor for c in v) for v in ints]


def dual_cycle(faces):
    graph = [[] for _ in faces]
    for a in adjacency(faces).values():
        i, j = a
        graph[i].append(j)
        graph[j].append(i)
    path, remain = [0], set(range(1, len(faces)))

    def search():
        a = path[-1]
        if not remain:
            return 0 in graph[a]
        if not any(i in remain for i in graph[0]):
            return False
        choices = [i for i in graph[a] if i in remain]
        forced = []
        for i in choices:
            count = sum(j in remain or j in (0, a) for j in graph[i])
            if count < 2:
                return False
            if count == 2:
                forced.append(i)
        if len(forced) > 1 and a != 0:
            return False
        for i in forced or choices:
            path.append(i)
            remain.remove(i)
            if search():
                return True
            remain.add(i)
            path.pop()
        return False

    check(search(), "no dual cycle")
    return path


def generate(layers, mixed):
    triangles, rim = disk(layers, mixed)
    points = realize(triangles, rim)
    p = len(points)-1
    faces = triangles+[(p, rim[j-1], rim[j]) for j in range(len(rim))]
    cycle = [faces[j] for j in dual_cycle(faces)]
    for v in range(p):
        starts = [j for j, f in enumerate(cycle) if v not in f and v in cycle[j-1]]
        if len(starts) == 1:
            s = starts[0]
            cells = [(v, *f) for f in cycle[s:]+cycle[:s] if v not in f]
            return dict(layers=layers, rim=rim, points=points, cycle=cycle,
                        pull=v, cells=cells)
    raise ValueError("no interval")


def sub(q, p):
    return tuple(a-b for a, b in zip(q, p))


def det(u, v, w):
    a, b, c = u
    d, e, f = v
    g, h, j = w
    return a*(e*j-f*h)-b*(d*j-f*g)+c*(d*h-e*g)


def verify(record, verbose=True):
    P = record["points"]
    n = len(P)
    C = [tuple(f) for f in record["cycle"]]
    ring = record["rim"]
    degree = len(ring)
    p, v = n-1, record["pull"]
    check(record["layers"] == 4 and n == 46 and degree in (8, 9), "wrong size")
    check(all(len(q) == 3 and all(type(a) is int for a in q) for q in P),
          "need integer triples")
    check(len(set(map(tuple, P))) == n, "repeated point")

    def valid_indices(q, size):
        return (len(q) == len(set(q)) == size
                and all(type(i) is int and 0 <= i < n for i in q))

    check(valid_indices(ring, degree) and p not in ring, "rim indices")
    check(type(v) is int and 0 <= v < n, "pull index")
    check(all(valid_indices(f, 3) for f in C), "facet indices")
    faces = {frozenset(f) for f in C}
    check(len(faces) == len(C) == 2*n-4, "face count")
    check(set().union(*faces) == set(range(n)), "site count")
    check(all(len(set(f) & set(C[j-1])) == 2 for j, f in enumerate(C)), "cycle")
    check({t for t in faces if p in t}
          == {frozenset((p, ring[j-1], ring[j])) for j in range(degree)}, "cap order")
    D, _ = disk(record["layers"], degree == 8)
    check({t for t in faces if p not in t} == set(map(frozenset, D)), "disk pattern")
    nbr = [{u for f in C if i in f for u in f if u != i} for i in range(n)]
    odd = {i for i, L in enumerate(nbr) if len(L) % 2}
    candidates = [i for i, L in enumerate(nbr) if odd <= L | {i}]
    check(candidates == [p], "site dominating the odd vertices")
    if degree == 9:
        check(odd == {p, *ring}, "even disk")
    else:
        check(any(odd == {ring[(j+k) % 8] for k in range(6)} for j in range(8)),
              "six consecutive odd neighbors")

    def volume(a, b, c, d):
        return det(sub(P[b], P[a]), sub(P[c], P[a]), sub(P[d], P[a]))

    hull = 0
    for a, b, c in C:
        signs = [volume(a, b, c, j) for j in range(n) if j not in (a, b, c)]
        check(min(signs) > 0 or max(signs) < 0, "facet support")
        hull += det(P[a], P[b], P[c]) * (-1 if signs[0] > 0 else 1)
    # Strict triangular support, all sites used, and 2n-4 facets exhaust
    # the hull. Both totals below are six times the actual volume.
    mesh = [tuple(t) for t in record["cells"]]
    check(all(valid_indices(t, 4) for t in mesh), "tetrahedron indices")
    cells = {f | {v} for f in faces if v not in f}
    check(cells == set(map(frozenset, mesh)) and len(mesh) == len(cells) == 83, "pull cells")
    starts = [j for j, f in enumerate(C) if v not in f and v in C[j-1]]
    check(len(starts) == 1, "one interval of incident facets")
    j = starts[0]
    check([frozenset(t) for t in mesh] ==
          [frozenset((v, *f)) for f in C[j:]+C[:j] if v not in f], "pull order")
    check(all(len(set(a) & set(b)) == 3 for a, b in zip(mesh, mesh[1:])), "mesh path")
    check(all(volume(*q) != 0 for q in mesh), "zero volume")
    check(hull == sum(abs(volume(*q)) for q in mesh), "total volume")
    if verbose:
        print(f"degree {degree}, {n} vertices, {len(C)} facets, "
              f"pull {v}, {len(mesh)} cells, {len(odd)} odd sites")


def spread_example(record):
    """Toggle the printed closed walk to check the stronger contact condition."""
    faces = record["cycle"]
    p, v = len(record["points"]) - 1, record["pull"]
    n = len(faces)
    graph = [{(i - 1) % n, (i + 1) % n} for i in range(n)]
    walk = [27, 53, 52, 56, 55, 18, 19, 24, 23, 31, 30, 26, 27]
    for a, b in zip(walk, walk[1:]):
        check(len(set(faces[a]) & set(faces[b])) == 2, "nonadjacent facets")
        graph[a] ^= {b}
        graph[b] ^= {a}
    check(all(len(g) == 2 for g in graph), "cycle degree")
    order = [0, min(graph[0])]
    while True:
        last, cur = order[-2:]
        nxt, = graph[cur] - {last}
        if nxt == 0:
            break
        check(nxt not in order and len(order) < n, "repeated facet")
        order.append(nxt)
    check(len(order) == n, "disconnected cycles")
    C = [faces[i] for i in order]
    ring = record["rim"]
    side = {frozenset((p, u, ring[(i + 1) % len(ring)])): i
            for i, u in enumerate(ring)}
    pairs, runs = [], []
    for j, f in enumerate(C):
        if p not in f:
            continue
        if p not in C[j - 1]:
            k = j
            while p in C[k % n]:
                k += 1
            runs.append(k - j)
        if p not in C[(j + 1) % n]:
            k = j + 1
            while p not in C[k % n]:
                k += 1
            pairs.append(sorted((side[frozenset(f)], side[frozenset(C[k % n])])))
    check(sorted(runs) == [2, 3, 4], "fan run lengths")
    check(sorted(pairs) == [[0, 1], [2, 3], [5, 6]], "side pairs")
    start, = [i for i, f in enumerate(C) if v not in f and v in C[i - 1]]
    mesh = [(v, *f) for f in C[start:] + C[:start] if v not in f]
    check(set(map(frozenset, mesh)) == set(map(frozenset, record["cells"])),
          "different set of tetrahedra")
    verify(dict(record, cycle=C, cells=mesh), verbose=False)
    print("Nonagon fan runs", runs, "and rim pairs", sorted(pairs))


def main():
    path = Path(__file__).with_name("hulls.json")
    args = sys.argv[1:]
    if args not in ([], ["--replay"], ["--write"]):
        raise SystemExit("Use no arguments to verify, --replay to compare or --write to regenerate.")
    if args != ["--write"]:
        saved = path.read_text()
        examples = json.loads(saved)
        check([len(e["rim"]) for e in examples] == [9, 8], "two examples")
        for example in examples:
            verify(example)
        spread_example(examples[0])
    if args:
        examples = [generate(4, mixed) for mixed in (False, True)]
        for example in examples:
            verify(example, verbose=args == ["--write"])
        data = json.dumps(examples, separators=(",", ":"))+"\n"
        if args == ["--replay"]:
            check(saved == data, "regenerated file differs")
            print("Regeneration matches the supplied JSON")
        else:
            path.write_text(data)


if __name__ == '__main__':
    main()
