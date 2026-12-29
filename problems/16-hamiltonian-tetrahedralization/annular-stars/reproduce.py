"""Run the two colorings and the vertex-preserving exchanges on exact inputs."""
from collections import Counter, defaultdict
from itertools import combinations
import argparse
import json

from geometry import (edge, tri, cyc, adjacency, signed, inside, fan, sphere,
                      comparison, string, second_star)
from check import audit

RED, BLUE = 0, 1


def paint(T, y, reverse=False):
    """Assign a minority on the first polygon and marked runs on the second."""
    outer, opening = T["D"], T["F"]
    c = {i: int(i != y) for i in opening}
    for u, (a, b, _, _) in T["parents"].items():
        c[u] = int(not (c[a] and c[b]))
    assert all(sum(c[x] for x in t) == 2 for t in outer)
    marked = {v for x in T["U"] if c[x] for v in T["lists"][x]}
    band = T["lists"][y][:]
    if reverse:
        band.reverse()
    force = set(band[1:])
    ear = T["E"]
    seed = {t for t in ear if set(t) & force}
    for x in {i for t in seed for i in t}:
        c[x] = int(x in force)
    owners = adjacency(ear)

    def grow(a, b, old, request=False):
        sides = owners[edge(a, b)]
        if len(sides) == 1:
            assert not request
            return
        t, = set(sides)-{old}
        z, = set(t)-{a, b}
        assert z not in c
        left = len(owners[edge(a, z)]) == 2
        right = len(owners[edge(z, b)]) == 2
        if request:
            assert c[a] == BLUE and c[b] == RED
            c[z] = RED if left else BLUE
            grow(a, z, t, left)
            grow(z, b, t, not left and z not in marked)
        elif c[a] != c[b]:
            c[z] = RED
            grow(a, z, t)
            grow(z, b, t)
        else:
            assert c[a] == RED
            c[z] = BLUE
            if z not in marked:
                assert left or right
            grow(z, a, t, z not in marked and left)
            grow(z, b, t, z not in marked and not left)

    for (a, b), pair in sorted(owners.items()):
        if len(pair) == 2 and len(seed.intersection(pair)) == 1:
            assert (c[a], c[b]) == (RED, RED)
            grow(a, b, next(iter(seed.intersection(pair))))
    assert all(0 < sum(c[x] for x in t) < 3 for t in ear)
    for u in T["U"]:
        L = T["lists"][u]
        if c[u] == BLUE:
            assert all(not (c[a] and c[b]) for a, b in zip(L, L[1:]))
        else:
            pos = [j for j, i in enumerate(L) if c[i] == RED]
            assert pos and pos == list(range(pos[0], pos[-1]+1))
            assert u != y or len(pos) == 1
    return c


def contour(T, c):
    F = T["F"]
    adj = defaultdict(list)
    for (a, b), (s, t) in T["adj"].items():
        if c[a] != c[b]:
            adj[s].append(t)
            adj[t].append(s)
    assert all(len(L) == 2 for L in adj.values())
    path = [F, min(adj[F])]
    while path[-1] != F:
        assert len(path) <= len(adj)
        nxt, = set(adj[path[-1]])-{path[-2]}
        path.append(nxt)
    assert len(path) == len(adj)+1
    return path[1:-1]


def free(T, f, g):
    if T["F"] in (f, g):
        return False
    a, b = sorted(set(f) & set(g))
    w, = set(f)-{a, b}
    z, = set(g)-{a, b}
    q = T["q"]
    return signed(q, w, z, a)*signed(q, w, z, b) < 0


def rim_order(T, star):
    ring = {}
    q = T["q"]
    for f in T["T"]:
        if star in f:
            a, b = sorted(set(f)-{star})
            if signed(q, star, a, b) < 0:
                a, b = b, a
            assert a not in ring
            ring[a] = b
    L = [min(ring)]
    while ring[L[-1]] != L[0]:
        L.append(ring[L[-1]])
        assert len(L) <= len(ring)
    assert len(L) == len(ring)
    return L


def ears(q, L):
    """Positive ear removal, including the test for a site on a new diagonal."""
    ring = L[:]
    ans = []
    while len(ring) > 3:
        for j, y in enumerate(ring):
            x, z = ring[j-1], ring[(j+1) % len(ring)]
            if signed(q, x, y, z) <= 0:
                continue
            if any(all(signed(q, a, b, w) >= 0 for a, b in cyc([x, y, z]))
                   for w in set(ring)-{x, y, z}):
                continue
            ans.append(tri(x, y, z))
            del ring[j]
            break
        else:
            raise AssertionError("No ear")
    ans.append(tri(*ring))
    return ans


def tree_path(adj, a, b):
    pred = {a: None}
    todo = [a]
    for v in todo:
        for w in sorted(adj[v]):
            if w not in pred:
                pred[w] = v
                todo.append(w)
    trace = [b]
    while trace[-1] != a:
        trace.append(pred[trace[-1]])
    return list(reversed(trace))


def prism(T, u, start, end, side, ring=None):
    """Construct the passages with a retained central polygon or all columns."""
    p = len(T["points"])-1
    L = rim_order(T, u) if ring is None else ring
    q = T["q"]
    if side == "outer":
        triangles = ears(q, L)
    else:
        core = sorted(set(L) & set(T["U"]))
        a, b = core
        i = L.index(a)
        if L[(i+1) % len(L)] != b:
            i, a, b = L.index(b), b, a
        R = L[i:] + L[:i]
        assert R[:2] == [a, b]
        w, z = R[2], R[-1]
        triangles = sorted(fan(R[2:], w)) + ears(q, [a, b, w, z])
    owners = adjacency(triangles)
    adj = {t: set() for t in triangles}
    for link in owners.values():
        if len(link) == 2:
            a, b = link
            adj[a].add(b)
            adj[b].add(a)
    spine = tree_path(adj, owners[start][0], owners[end][0])
    arms = []
    for v in spine:
        branch = []
        queue = [v]
        for t in queue:
            for z in sorted(adj[t] - set(spine) - set(queue)):
                queue.append(z)
                branch.append(z)
        arms.append(branch)
    assert len(spine)+sum(map(len, arms)) == len(triangles)

    def column(j, upper):
        chain = [spine[j]]+arms[j]
        assert all(b in adj[a] for a, b in zip(chain, chain[1:]))
        return [frozenset((*t, pole)) for pole, row in (
            (upper, chain), (p if upper == u else u, reversed(chain))) for t in row]

    if side == "inner":
        assert len(spine) == 2
        return column(0, p)+column(1, u)
    a, b, _, _ = T["parents"][u]
    root, = owners[edge(a, b)]
    assert inside(q, u, *root)
    j, = [i for i, t in enumerate(spine) if t == root or root in arms[i]]
    lead = []
    for i in range(j):
        lead.extend(column(i, u if i % 2 else p))
    tail = []
    for d, i in enumerate(range(len(spine)-1, j, -1)):
        tail.extend(column(i, u if d % 2 else p))
    middle = spine[j]
    ent = start if not lead else tuple(sorted(set(middle) & set(spine[j-1])))
    out = end if not tail else tuple(sorted(set(middle) & set(spine[j+1])))
    assert ent != out
    sides = [e for e, t in adjacency([middle]+arms[j]).items() if len(t) == 1]
    route = [ent]
    while len(route) < len(sides):
        nxt, = [e for e in sides if e not in route and set(e) & set(route[-1])
                and (len(route) > 1 or e != out)]
        route.append(nxt)
    assert route[-1] == out
    sectors = [frozenset((p, u, *e)) for e in route]
    return lead+sectors+tail[::-1]


def traversal(T, y, reverse=False):
    c = paint(T, y, reverse)
    F = T["F"]
    p = len(T["points"])-1
    path = contour(T, c)
    place = {v: i for i, v in enumerate(path)}
    omitted = T["T"]-set(path)-{F}
    neighbors = {f: sorted(g for e in combinations(f, 2)
                            for g in T["adj"][e] if g != f) for f in omitted}
    frozen = {f for f in omitted if not any(free(T, f, g) for g in neighbors[f])}
    patched = set()
    replace = {}
    stats = Counter()

    def star(u, side):
        full = {t for t in T["T"] if u in t}
        assert not (patched & full) and F not in full
        a, b = min(place[t] for t in full if t in place), max(
            place[t] for t in full if t in place)
        assert set(path[a:b+1]) == full-omitted
        i = path[a-1] if a else F
        j = path[b+1] if b+1 < len(path) else F
        first = tuple(sorted(set(path[a]) & set(i)))
        last = tuple(sorted(set(path[b]) & set(j)))
        assert len(first) == len(last) == 2 and u not in first+last
        replace[a] = (b, prism(T, u, first, last, side))
        patched.update(full)
        stats[side] += 1

    for t in sorted(omitted & T["Q"]):
        if t in patched:
            continue
        u, = set(t) & set(T["U"])
        if len(T["lists"][u]) > 2:
            star(u, "outer")
    for t in sorted(omitted-patched):
        host = [g for g in neighbors[t] if len(set(t) & set(g) & set(T["U"])) == 1
                and len(set(t) & set(g) & set(T["V"])) == 1 and free(T, t, g)]
        if not host:
            assert t in T["P"]
            v, = set(t) & set(T["V"])
            star(v, "inner")
            continue
        g = min(host)
        assert g not in patched and g in place
        i = place[g]
        a, b = sorted(set(t) & set(g))
        x, = set(g)-{a, b}
        z, = set(t)-{a, b}
        if a not in (path[i-1] if i else F):
            a, b = b, a
        assert a in (path[i-1] if i else F)
        cells = [frozenset((p, x, z, a)), frozenset((x, z, a, b)),
                 frozenset((p, x, z, b))]
        replace[i] = (i, cells)
        patched.update([t, g])
        stats["pair"] += 1
    assert omitted <= patched
    out = []
    i = 0
    while i < len(path):
        if i in replace:
            b, cells = replace[i]
            out.extend(cells)
            i = b+1
        else:
            out.append(frozenset((*path[i], p)))
            i += 1
    marks = [sorted(set(t) & set(F) | {p}) for t in [path[0], path[-1]]]
    cert = {"opening": F, "points": T["points"], "sphere": sorted(T["T"]),
            "marks": marks, "path": list(map(sorted, out)),
            "facet": T["V"] if T["flat"] else []}
    return cert, len(omitted), len(frozen), stats


def sample(name, T, y, full, folder=None, reverse=False):
    cert, n, b, counts = traversal(T, y, reverse)
    loss = audit(cert, full)
    if folder is not None:
        file = folder / f"{name}-{y}.json"
        with file.open("x") as dest:
            json.dump(cert, dest, separators=(",", ":"))
            dest.write("\n")
    print(f"{name:11} {y:3} {len(T['points']):4} {n:4} {b:4} "
          f"{counts['outer']:4} {counts['inner']:4} {counts['pair']:4} "
          f"{len(cert['path']):5} {loss:5}", flush=True)
    return n, b, counts


def main():
    from pathlib import Path
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", type=Path, help="write certificates to a fresh directory")
    parser.add_argument("--full", action="store_true", help="separate every pair even on large examples")
    args = parser.parse_args()
    if args.write:
        args.write.mkdir(parents=True, exist_ok=False)
    print("family        y   n   miss lock    X    Y pair cells  lost", flush=True)
    for k in [6, 22, 51]:
        T = sphere(string(k))
        n, b, stats = sample("chain"+str(k), T, 4, True, args.write)
        assert n == k and b >= k-3 and stats["outer"] == 1
    T = sphere(second_star())
    n, b, stats = sample("second", T, 3, True, args.write, reverse=True)
    assert stats["inner"] == 1
    for k in [1, 2, 4]:
        T = sphere(comparison(k))
        for y in T["F"]:
            sample("blocks"+str(k), T, y, args.full, args.write)


if __name__ == "__main__":
    main()
