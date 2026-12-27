"""Generate rational polytope realizations and ordered tetrahedra.
Run without arguments for a reproducibility check, or --write to regenerate.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
import json
from math import lcm
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
D = json.loads((HERE / "disk.json").read_text())
TRI = list(map(tuple, D["triangles"]))
CAP = D["cap"]
PAIRS = list(map(tuple, D["hinges"]))
EXTRA = tuple(D["extra"])
P = -1


def edge(a, b):
    return tuple(sorted((a, b)))


def sides(t):
    return [edge(a, b) for a, b in combinations(t, 2)]


def owners(tri):
    result = {}
    for i, t in enumerate(tri):
        for e in sides(t):
            result.setdefault(e, []).append(i)
    assert all(len(s) == 2 for s in result.values())
    return result


def det(q, a, b, c):
    x, y = q[a]
    u, v = q[b]
    h, k = q[c]
    return (u-x)*(k-y) - (v-y)*(h-x)


def opposite(t, e):
    x, = set(t) - set(e)
    return x


def surface(tri, cap, candidates, flat, weight):
    """Harmonic coordinates and affine pieces of the convex lift."""
    V = sorted(set().union(*map(set, tri)))
    assert V == list(range(len(V)))
    rim = tri[cap]
    n = len(V)
    W = [[Q(0)] * (n+2) for _ in V]
    dual = owners(tri)
    w = {e: (0 if e in flat else 1 if e in candidates else weight) for e in dual}
    for (i, j), t in w.items():
        W[i][i] += t
        W[j][j] += t
        W[i][j] -= t
        W[j][i] -= t
    for i in rim:
        W[i] = [Q(i == j) for j in V] + [Q(i == rim[1]), Q(i == rim[2])]
    for i in V:
        c = W[i][i]
        assert c
        W[i] = [x / c for x in W[i]]
        for j in V:
            if j != i and W[j][i]:
                W[j] = [x - W[j][i]*y for x, y in zip(W[j], W[i])]
    q = {v: tuple(W[v][-2:]) for v in V}
    for e in candidates:
        a, b = e
        u, v = [opposite(tri[i], e) for i in dual[e]]
        if det(q, u, v, a) * det(q, u, v, b) >= 0:
            return None
    start = 0 if cap else 1
    work = [start]
    affine = {start: (Q(0), Q(0), Q(0))}
    for i in work:
        for e in sides(tri[i]):
            j, = set(dual[e]) - {i}
            if j == cap:
                continue
            a, b = e
            sign = det(q, a, b, opposite(tri[i], e))
            assert sign
            if sign < 0:
                a, b = b, a
            x, y = q[a]
            u, v = q[b]
            delta = (y-v, u-x, x*v-y*u)
            nxt = tuple(r - w[e]*s for r, s in zip(affine[i], delta))
            if j in affine:
                assert nxt == affine[j]
            else:
                affine[j] = nxt
                work.append(j)
    z = {}
    for i, (a, b, c) in affine.items():
        for v in tri[i]:
            x, y = q[v]
            h = a*x + b*y + c
            if v in z:
                assert z[v] == h
            z[v] = h
    base = [z[v] for v in rim]
    z = {v: z[v] - ((1-x-y)*base[0] + x*base[1] + y*base[2])
         for v, (x, y) in q.items()}
    assert set(z) == set(V)
    assert all((t == 0 if i in rim else t < 0) for i, t in z.items())
    return q, z


def draw(tri, cap, candidates, flat):
    for j in range(60):
        answer = surface(tri, cap, candidates, flat, 2**(j+1))
        if answer:
            return answer
    raise ValueError("no drawing in the sample weight range")


def rows(q, h):
    a = 1 - min(h.values())
    result = []
    for v in range(len(q)):
        x, y = q[v]
        p = (x, y, Q(1), h[v] + a)
        scale = lcm(*(c.denominator for c in p))
        result.append([int(scale*t) for t in p])
    return result


@lru_cache(maxsize=None)
def local(flat):
    return draw(TRI, CAP, PAIRS + [EXTRA], PAIRS[:int(flat)])


def linked(tri, T, root, mask):
    """Follow the two crossed sides at a mixed triangle."""
    used = {}
    for i, t in enumerate(tri):
        heads = []
        for e in sides(t):
            if len({mask >> v & 1 for v in e}) == 2:
                j, = set(T[e]) - {i}
                heads.append(j)
        if heads:
            assert len(heads) == 2
            used[i] = heads
    trace = [root]
    while True:
        i = trace[-1]
        j = next(v for v in used[i] if len(trace) < 2 or v != trace[-2])
        if j == root:
            break
        assert j not in trace
        trace.append(j)
    assert set(trace) == set(used)
    return trace


def lift_local(entry, out, flat):
    """Read the disk from one of its outside ports to another."""
    single, = set(entry) & set(out)
    key = str(single) if single != 8 else "flat" if flat else "extra"
    tri = TRI.copy()
    if key == "flat":
        tri[11], tri[17] = (9, 10, 3), (7, 3, 10)
    T = owners(tri)
    route = linked(tri, T, CAP, D["masks"][key])
    if route[1] not in T[entry]:
        route = [CAP] + route[:0:-1]
    assert route[1] in T[entry] and route[-1] in T[out]
    missing = set(range(42)) - set(route)
    host = {}
    for j in missing:
        e, = [s for s in sides(tri[j]) if s in PAIRS + [EXTRA]]
        i, = set(T[e]) - {j}
        assert i in route and i != CAP and i not in host
        host[i] = e, opposite(tri[j], e)
    result = []
    for before, i in zip(route, route[1:]):
        if i not in host:
            result.append((P, *tri[i]))
            continue
        e, b = host[i]
        a = opposite(tri[i], e)
        t, = set(e) & set(tri[before])
        u, = set(e) - {t}
        result.extend([(P, a, b, t), (a, b, t, u), (P, a, b, u)])
    return result


def task(cells, cost, contacts=()):
    return dict(path=cells, loss=cost, marks=contacts)


def specimen(flat):
    paths = []
    for x in TRI[CAP]:
        e, g = [s for s in sides(TRI[CAP]) if x in s]
        paths.append(task(lift_local(e, g, flat), int(not flat and x == 8), [e, g]))
    return dict(name="flat" if flat else "strict", tri=TRI, cap=CAP,
                rows=rows(*local(flat)), permitted=PAIRS, extra=[EXTRA],
                flat=PAIRS[:int(flat)], paths=paths)


def frame(m):
    return [(m+r, i, (i+1) % m) for r in range(2) for i in range(m)]


def path_pair(m):
    # Open the two rims of the prism, join them at rungs 5 and 6,
    # then delete the face used as the opening.
    mark = [1, 0, *range(m-1, 5, -1), *range(m+6, 2*m),
            *range(m, m+6), 5, 4, 3]
    free = [m, *range(2*m-1, m+5, -1), *range(6, m), 0, 1,
            m+1, m+2, m+3, 3, 4, 5, m+5, m+4]
    assert len(mark) == len(free) == 2*m-1
    assert set(mark) == set(free) == set(range(2*m)) - {2}
    return mark, free


def family(k, switches):
    m = 4*k + 2
    outer = frame(m)
    rim = outer[2]
    removed = [(6, 7)]
    q, z = draw(outer, 2, removed, [])
    new = [rim]
    flat, extra = [], []
    info = {}
    for j in range(k):
        c = 4*j
        for i in [(c-1) % m, c+1, m+c]:
            t = outer[i]
            a, b = sorted(set(t) & set(outer[c]))
            rest, = set(t) - {a, b}
            mapping = {11: a, 13: b, 8: rest, P: P}
            flip = i == m+c and j in switches
            points, height = local(flip)
            for site in range(23):
                if site in mapping:
                    continue
                v = len(q)
                mapping[site] = v
                x, y = points[site]
                w = [(1-x-y, rest), (x, b), (y, a)]
                q[v] = tuple(sum(d*q[u][s] for d, u in w) for s in range(2))
                z[v] = sum(d*z[u] for d, u in w) + height[site] / 10**10
            assert i not in info
            info[i] = mapping, flip
            for j0, f in enumerate(TRI):
                if j0 != CAP:
                    new.append(tuple(mapping[u] for u in f))
            for e in PAIRS:
                side = edge(*(mapping[u] for u in e))
                removed.append(side)
                if flip and e == PAIRS[0]:
                    flat.append(side)
            extra.append(edge(*(mapping[u] for u in EXTRA)))
    new.extend(t for i, t in enumerate(outer) if i != 2 and i not in info)
    assert len(q)+1 == 64*k+5

    def fill(path, marked):
        cells = []
        for j, i in enumerate(path):
            if i not in info:
                cells.append((P, *outer[i]))
                continue
            label, flip = info[i]
            inv = {v: x for x, v in label.items()}

            def contact(t):
                if t < 0 or t >= len(path):
                    if not marked:
                        return (11, 13)
                    face = rim
                else:
                    face = outer[path[t]]
                return edge(*(inv[u] for u in set(face) & set(outer[i])))

            route = lift_local(contact(j-1), contact(j+1), flip)
            cells.extend(tuple(label[u] for u in cell) for cell in route)
        return task(cells, k - len(switches) - (0 if marked else 2),
                    [(2, m), (3, m)] if marked else [])

    marked, free = path_pair(m)
    return dict(name=f"prism-{k}-{len(switches)}", tri=new, cap=0,
                rows=rows(q, z), permitted=removed, flat=flat, extra=extra,
                paths=[fill(marked, True), fill(free, False)])


def main():
    records = [specimen(False), specimen(True), family(2, set()), family(3, {2})]
    text = json.dumps(records, separators=(",", ":")) + "\n"
    target = HERE / "realizations.json"
    if sys.argv[1:] == ["--write"]:
        target.write_text(text)
    else:
        assert not sys.argv[1:]
        assert target.read_text() == text
    for d in records:
        print(d["name"], len(d["rows"])+1, "vertices, cells/loss",
              [(len(p["path"]), p["loss"]) for p in d["paths"]])


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("enable assertions")
    main()
