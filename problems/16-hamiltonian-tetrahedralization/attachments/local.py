"""All-fillings checks of the two local obstructions and positive controls."""
from itertools import combinations, product
from pathlib import Path
from collections import defaultdict
from functools import lru_cache
import json

from check import Geometry


def facets(g):
    walls = {g.support(t) for t in combinations(g.points, 3)}
    walls.discard(None)
    for x in g.points:
        assert set.intersection(*(set(f) for f in walls if x in f)) == {x}
    assert sum(len(f)-2 for f in walls) == 2*len(g.points)-4
    return walls


def enumerate_meshes(g, keep):
    """Cover exposed triangles. The quadrilateral is tried in both directions."""
    walls = facets(g)
    base, = [f for f in walls if len(f) != 3]
    assert len(base) == 4
    cells = {frozenset(t) for t in combinations(g.points, 4) if g.det(*t)}
    sides = {t: {t-{v} for v in t} for t in cells}
    owners = defaultdict(set)
    banned = {t: {t} for t in cells}
    for t in cells:
        for f in sides[t]:
            owners[f].add(t)
    for a, b in combinations(cells, 2):
        if not g.compatible(a, b):
            banned[a].add(b)
            banned[b].add(a)
    out = set()

    def visit(remaining, choices, fixed):
        if not remaining:
            T = frozenset(fixed)
            assert T not in out
            g.mesh(list(T), "old", 4)
            out.add(T)
            return
        ways = min((owners[f] & choices for f in remaining), key=len)
        for t in ways:
            visit(remaining ^ sides[t], choices - banned[t], fixed + [t])

    diagonals = 0
    for a, b in combinations(base, 2):
        c, d = base-{a, b}
        if g.det(a, b, c, "p") * g.det(a, b, d, "p") >= 0:
            continue
        diagonals += 1
        boundary = (walls-{base}) | {base-{c}, base-{d}}
        pool = cells
        for t in keep:
            assert t in pool
            boundary ^= sides[t]
            pool = pool - banned[t]
        visit(boundary, pool, keep)
    assert diagonals == 2
    return [T-set(keep) for T in out]


def route(mesh, matching):
    """Insert a compulsory vertex on every exterior link, then find a cycle."""
    cells = list(mesh)
    graph = [{j for j, b in enumerate(cells) if len(a & b) == 3} for a in cells]

    def owner(f):
        i, = [i for i, t in enumerate(cells) if f <= t]
        return i

    for f, g in matching:
        i, j = owner(f), owner(g)
        if i == j:
            return len(cells) == len(matching) == 1
        graph[i].add(len(graph))
        graph[j].add(len(graph))
        graph.append({i, j})
    if any(len(r) < 2 for r in graph):
        return False
    root = len(graph)-1
    other, start = sorted(graph[root])
    adj = [sum(1 << v for v in s) for s in graph]

    @lru_cache(maxsize=None)
    def path(x, todo):
        if todo == 0:
            return other in graph[x]
        potential = todo & adj[x]
        while potential:
            v = potential & -potential
            if path(v.bit_length()-1, todo-v):
                return True
            potential -= v
        return False

    return path(start, ((1 << root)-1) ^ (1 << start) ^ (1 << other))


def pairings(items):
    if not items:
        yield []
    else:
        for j in range(1, len(items)):
            for rest in pairings(items[1:j]+items[j+1:]):
                yield [(items[0], items[j])]+rest


def ports(order):
    return [frozenset(("p", u, v)) for u,v in zip(order, order[1:]+order[:1])]


def stars():
    raw = [(2,0,1,2),(0,2,2,3),(-2,-1,3,4),(-5,-5,10,11),(-1,-2,3,4),
           (0,0,1,1),(0,0,0,1)]
    g = Geometry(dict(zip("abczdpx", raw)))
    ring = ports("abczd")
    assert facets(g) == set(map(frozenset, "abp abx azd azp adx bcz bzp bcx czdx".split()))
    assert [s for s in combinations(g.points, 4) if not g.det(*s)] == [tuple("czdx")]
    F = list(map(frozenset, ("pbcz","pazd")))
    meshes = enumerate_meshes(g, F)
    assert len(meshes) == 7
    whole = [["p", *t] for t in ("xab", "xbc", "bcz", "czd", "xcd", "xda", "azd")]
    g.mesh(whole, "path", 4)

    def fails(M):
        return not any(route(t, [(ring[i], ring[j]) for i, j in M]) for t in meshes)

    tests = [M for k in [2,4] for subset in combinations(range(5), k)
             for M in pairings(list(subset))]
    impossible = [M for M in tests if fails(M)]
    assert impossible == [[(1,4)], [(1,4),(2,3)]], impossible
    print("star", len(meshes), "fillings,", len(tests), "matchings,", impossible, "fail")

    # Matching dependence in the lower polygon, both strict and aligned.
    for y, w in [(15,24), (0,20)]:
        points = [(0,0,60),(0,-30,30),(30,0,30),(0,30,30),
                  (-w,w,w),(-30,y,30),(0,0,0)]
        g = Geometry({i: [*t,1] for i,t in zip("xabcwdp", points)})
        pairs = [(frozenset(a),frozenset(b)) for a,b in [("pbc","pda"),("pcw","pwd")]]
        for success, diagonal in [(False, ["bxwc","bxwd"]), (True, ["bxcd","bwcd"])]:
            data = ["pbcw","pbwd"] + diagonal
            data += (["pbdx","pxda","pxab"] if y else ["pbad","xbad"])
            T = g.mesh(data, "old", 4)[0]
            assert route(T, pairs) == success
        print("strict" if y else "aligned", "first diagonal fails, second closes")


def tips():
    reports = []
    r = ports("sbtuqv")
    links = [(r[i], r[j]) for i,j in ((0,1),(2,5),(3,4))]
    for h in (3, 4):
        rows = [(-2,-2,0,1),(0,-3,h,h+1),(2,-2,0,1),(2,2,0,1),
                (0,3,3,4),(-2,2,0,1),(0,0,1,1)]
        g = Geometry(dict(zip("sbtuqvp", rows)))
        assert facets(g) == set(r) | set(map(frozenset, ("stuv","sbt","uqv")))
        assert all((g.det(*s) == 0) == (h == 3) for s in ("bqvs", "bqtu"))
        meshes = enumerate_meshes(g, [])
        reports.append((len(meshes), sum(route(T, links) for T in meshes)))
        g.mesh(["psbt", "pstu", "puvs", "puvq"], "path", 4)
    assert reports == [(18,0),(26,2)]
    print("two tips, (fillings, successes)", reports)


def dissection(poly):
    if len(poly) < 3:
        yield []
        return
    for j in range(1, len(poly)-1):
        for a in dissection(poly[:j+1]):
            for b in dissection(poly[j:]):
                yield a+b+[frozenset([poly[0], poly[j], poly[-1]])]


def reserve():
    # Three independent returns, one at every tip. Test all choices of
    # the two port faces including the base, plus all even free contacts.
    obj = json.loads(Path(__file__).with_name("chain-333.json").read_text())
    g = Geometry({i: v for i,v in obj["vertices"].items() if i[0] in "pdxcb"})
    rim, C, caps = [], [], []
    for i in "210":
        d, x, b, c = [z+i for z in "dxbc"]
        rim.extend([d,x,b,c])
        C.extend([d,x,c])
        caps.append(frozenset([x,b,c]))
    side = ports(rim)
    assert facets(g) == set(side+caps+[frozenset(C)])
    options = [list(combinations([side[j+1], side[j+2], cap], 2))
               for j,cap in zip((0,4,8), caps)]
    requests = [list(choices)+free for choices in product(*options)
                for free in [[]]+[[edge] for edge in combinations(side[3::4],2)]]
    assert len(requests) == 108
    accepted = 0
    for base in dissection(C):
        for q in rim[2::4]:
            T = [f | {q} for f in side+caps+base if q not in f]
            pending = [r for r in requests if not route(T,r)]
            if len(pending) < len(requests):
                g.mesh([list(t) for t in T], "old", 9)
                accepted += 1
            requests = pending
            if not requests:
                print("three tips, all 108 requests, checked fillings", accepted)
                return
    raise AssertionError(requests)


if __name__ == "__main__":
    stars()
    tips()
    reserve()
