"""Exact coordinates for the test cases, by a rational lift of the dual map."""
from fractions import Fraction as Q
import json
from math import gcd, lcm
from pathlib import Path

from cones import build, cap_passage, incidence, perimeter, solve, trials

if not __debug__:
    raise RuntimeError("run without -O")


def rational_polar(facets):
    """Harmonic drawing with triangular exterior. Integrate unit stresses.

    The coordinates are only a way of generating inputs. The verifier starts
    from the integers and checks the supporting planes independently.
    """
    owners, at = incidence(facets)
    root = next(v for v in sorted(at) if len(at[v]) == 3)
    outer = sorted(at[root])
    n = len(facets)
    adj = [set() for _ in range(n)]
    for i, j in owners.values():
        adj[i].add(j)
        adj[j].add(i)
    xy = dict(zip(outer, [(Q(1), Q(0)), (Q(0), Q(1)), (Q(-1), Q(-1))]))
    inside = sorted(set(range(n))-set(outer))
    M = []
    for i in inside:
        row = [len(adj[i]) if j == i else -int(j in adj[i]) for j in inside]
        row += [sum(xy[j][k] for j in outer if j in adj[i]) for k in range(2)]
        M.append(list(map(Q, row)))
    for i in range(len(M)):
        M[i] = [x / M[i][i] for x in M[i]]
        for j in range(len(M)):
            if i != j and M[j][i]:
                M[j] = [a-M[j][i]*b for a, b in zip(M[j], M[i])]
    xy.update({i: row[-2:] for i, row in zip(inside, M)})

    def affine(h, i):
        x, y = xy[i]
        a, b, c = h
        return a*x+b*y+c

    first = min(set(at)-{root})
    heights = {first: (Q(0), Q(0), Q(0))}
    queue = [first]
    for u in queue:
        for (a, b), (i, j) in owners.items():
            if u not in (a, b) or root in (a, b):
                continue
            v = a+b-u
            x, y = xy[i]
            z, w = xy[j]
            step = (y-w, z-x, x*w-y*z)
            left = min(at[u]-{i, j})
            assert affine(step, left)
            sign = 1 if affine(step, left) > 0 else -1
            new = tuple(a-sign*b for a, b in zip(heights[u], step))
            if v not in heights:
                heights[v] = new
                queue.append(v)
            assert heights[v] == new
    assert len(heights) == len(at)-1
    for i in range(n):
        top = max(affine(h, i) for h in heights.values())
        assert {u for u in heights if affine(heights[u], i) == top} == set(facets[i])-{root}
    x, y, z = [max(affine(h, i) for h in heights.values()) for i in outer]
    k = (x+y+z)/3
    center = (max(h[2] for h in heights.values()) + k)/2
    assert center < k
    heights[root] = (x-k, y-k, k)
    points = []
    for v in range(len(at)):
        a, b, c = heights[v]
        points.append([x/(center-c) for x in (a, b, Q(-1))])
    scale = lcm(*(x.denominator for row in points for x in row))
    ints = [[int(x*scale) for x in row] for row in points]
    g = gcd(*(abs(x) for row in ints for x in row))
    return [[x//g for x in row] for row in ints]


def prism(n):
    return [list(range(n)), list(range(n, 2*n))] + [
        [i, (i+1) % n, (i+1) % n+n, i+n] for i in range(n)]


def join(F, L, G, R):
    """Identify L with R in the indicated order, omitting the two caps."""
    assert len(L) == len(R)
    a = next(f for f in F if set(f) == set(L))
    b = next(f for f in G if set(f) == set(R))
    new = sorted(set().union(*G)-set(b))
    m = max(map(max, F))+1
    ids = {**dict(zip(R, L)), **dict(zip(new, range(m, m+len(new))))}
    return [f for f in F if f != a]+[[ids[v] for v in f] for f in G if f != b]


def broad(n, blocks):
    """A chain of n-prisms sharing a vertical edge in every square seam."""
    F = prism(n)
    for _ in range(1, blocks):
        a = next(row for row in F if {0, n} <= set(row))
        i = a.index(0)
        j = 1 if a[i-1] == n else -1
        face = [a[(i+j*h) % 4] for h in range(4)]
        F = join(F, face, prism(n), [0, 1, n+1, n])
    return F


def book(depth):
    """Two diagonals, each carried through a chain of cubes."""
    side = prism(4)[2:]
    F = side + [[a, a+1, a+2] for a in [0, 4]] + [[a, a+2, a+3] for a in [0, 4]]
    G = side + [[0, 1, 2], [0, 2, 3], [4, 5, 6, 7]]
    for a in [0, 4]:
        for _ in range(depth):
            cap = next(f for f in F if len(f) == 3 and {a, a+2} <= set(f))
            third, = set(cap)-{a, a+2}
            F = join(F, [a, third, a+2], G, [0, 1, 2])
    return F

def expansion(h, omit=0):
    # Cube with one diagonal. The cap is 012 and the other upper face 023.
    cap = prism(4)[1:]+[[0, 2, 3]]
    tri, p = [0, 1, 2], 8
    flats = [(0, 2), (0, 1)][:h]
    free = sorted(set(perimeter(tri))-set(flats))
    attached = free[:omit]+free[omit+1:] if not h else free
    sphere = []
    for row in cap:
        new = []
        for v, e in zip(row, perimeter(row)):
            new.append(v)
            if e in flats:
                new.append(p)
        sphere.append(new)
    host = [[p, *tri]]
    for e in free:
        if e not in attached:
            sphere.append([p, *e])
            continue
        q = 9+attached.index(e)
        host.insert(0 if q == 9 else len(host), [q, p, *e])
        sphere.extend([[q, *s] for s in perimeter([p, *e])])
    result = cap_passage(cap, tri, p, flats, attached)
    path = host[:1]+list(map(list, result["tetrahedra"]))+host[2:]
    return dict(name=f"seam-{h}-{omit}", points=rational_polar(sphere), facets=sphere,
                cap=cap, section=tri, flats=flats, marks=attached, host=host,
                result=result, path=path)


def record(name, F):
    data = next(trials(F))
    result = build(data)
    row = dict(name=name, points=rational_polar(F), facets=F, result=result)
    if name == "prisms":
        assert result["cycle"]
        pair = [data[2][0], data[2][-1]]
        row.update(marked=build(data, pair), other=solve(F, result["apex"]))
    return row


def obstruction():
    """The eight-vertex example from gluing/seam.md."""
    letters = "abcpqrxy"

    def vertices(word):
        return [letters.index(x) for x in word]

    def groups(words):
        return list(map(vertices, words.split()))

    cap = groups("car arq aqb bqr bcr")
    tri = vertices("abc")
    host = groups("xpac pabc ypbc")
    F = cap + groups("pab xpa xac xpc ypb ybc ypc")
    marks = [(0, 2), (1, 2)]
    p = letters.index("p")
    R = cap_passage(cap, tri, p, [], marks)
    path = host[:1]+list(map(list, R["tetrahedra"]))+host[2:]
    expected = groups("xpac pcar parq paqb pbqr pbcr ypbc")
    assert list(map(set, path)) == list(map(set, expected))
    return dict(name="obstruction", labels=letters, points=rational_polar(F),
                facets=F, cap=cap, section=tri, flats=[], marks=marks,
                host=host, result=R, path=path,
                before=host+groups("qabc qcar qcbr"),
                after=groups("xpac ypbc qcar qcbr pqac pqbc pqab"))


def cases():
    yield record("prisms", broad(9, 3))
    yield record("books", book(3))
    yield obstruction()
    for omit in range(3):
        yield expansion(0, omit)
    yield expansion(1)
    yield expansion(2)


if __name__ == "__main__":
    rows = list(cases())
    for row in rows:
        result = row["result"]
        print(row["name"], len(row["points"]), len(result["tetrahedra"]),
              "cycle" if result["cycle"] else "path", result.get("contracted"))
    path = Path(__file__).with_name("examples.json")
    path.write_text(json.dumps(rows, separators=(",", ":"))+"\n")
