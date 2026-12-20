"""Verify hulls, all simplex pairs, volumes, contacts and walks over integers.

Uses only the Python standard library. No import from the construction.
"""
from collections import Counter, defaultdict
from copy import deepcopy
from functools import cache
from itertools import combinations, permutations
from json import loads
from math import gcd, lcm
from pathlib import Path

if not __debug__:
    raise RuntimeError("enable assertions")


def sides(row):
    return {frozenset((a, b)) for a, b in zip(row, row[1:]+row[:1])}


def verify(row):
    pts = row["points"]
    n = len(pts)
    assert all(len(p) == 3 and all(type(q) is int for q in p) for p in pts)
    assert len(set(map(tuple, pts))) == n
    vertices = frozenset(range(n))
    stats = Counter()

    @cache
    def det(i, j, k, l):
        x, y, z = pts[i]
        a, b, c = pts[j]
        d, e, f = pts[k]
        g, h, m = pts[l]
        return ((a-x)*((e-y)*(m-z)-(h-y)*(f-z))
                - (b-y)*((d-x)*(m-z)-(g-x)*(f-z))
                + (c-z)*((d-x)*(h-y)-(g-x)*(e-y)))

    def hull(V, faces):
        whole = {frozenset(F) for F in faces}
        assert len(whole) == len(faces) and frozenset.union(*whole) == V
        edge_count = Counter()
        for F in faces:
            S = set(F)
            assert len(F) == len(S) >= 3
            assert all(det(*F[:3], i) == 0 for i in F)
            signs = [det(*F[:3], j) for j in V-S]
            assert min(signs) > 0 or max(signs) < 0
            z = min(V-S)
            for a, b in zip(F, F[1:]+F[:1]):
                vals = [det(a, b, c, z) for c in S-{a, b}]
                assert min(vals) > 0 or max(vals) < 0
            edge_count.update(sides(F))
        # Every certified support polygon has its edges paired, so by
        # connectedness of the actual hull dual no face can be missing.
        assert set(edge_count.values()) == {2}
        assert len(V)+len(faces) == 2+len(edge_count)
        for v in V:
            assert frozenset.intersection(*(s for s in whole if v in s)) == {v}
        return set(edge_count)

    # A common positive rescaling of the affine space, followed by
    # positive homogeneous row scaling, makes the circuit minors short.
    factors = [gcd(*v) or 1 for v in pts]
    scale = lcm(*factors)
    hom = [[x//d for x in v]+[scale//d] for v, d in zip(pts, factors)]

    @cache
    def minor(i, j, k, l):
        x, y, z, t = hom[i]
        a, b, c, u = hom[j]
        d, e, f, v = hom[k]
        g, h, m, w = hom[l]
        return ((x*b-y*a)*(f*w-v*m) - (x*c-z*a)*(e*w-v*h)
                + (x*u-t*a)*(e*m-f*h) + (y*c-z*b)*(d*w-v*g)
                - (y*u-t*b)*(d*m-f*g) + (z*u-t*c)*(d*h-e*g))

    @cache
    def circuit(s):
        # A minimal affine dependence has size four or five. The hull
        # check ensures that all sites are extreme, excluding three on a line.
        extra = ()
        if len(s) == 4:
            if minor(*s):
                return None
            extra = (next(i for i in range(n) if minor(*s[:3], i)),)
        minors = [(-1)**i * minor(*(s[:i]+s[i+1:]+extra)) for i in range(len(s))]
        if 0 in minors:
            return None
        for j in range(4):
            assert sum(u*hom[v][j] for u, v in zip(minors, s)) == 0
        pos = frozenset(v for v, u in zip(s, minors) if u > 0)
        assert 2 <= len(pos) <= len(s)-2
        return pos, frozenset(s)-pos

    @cache
    def pair(a, b):
        for r in [4, 5]:
            for q in combinations(sorted(a | b), r):
                sep = circuit(q)
                if sep:
                    x, y = sep
                    assert not (x <= a and y <= b or y <= a and x <= b)

    def mesh(V, F, data, closed=False, test_order=True):
        cells = list(map(frozenset, data))
        assert cells and len(set(cells)) == len(cells)
        assert frozenset.union(*cells) == V
        table = defaultdict(list)
        volume = 0
        for t in cells:
            assert len(t) == 4 and det(*sorted(t))
            volume += abs(det(*sorted(t)))
            for v in t:
                table[t-{v}].append(det(*sorted(t-{v}), v))
        assert all(len(w) == 1 or len(w) == 2 and w[0]*w[1] < 0 for w in table.values())
        bd = {t for t in table if len(table[t]) == 1}
        assert all(sum(t <= set(f) for f in F) == 1 for t in bd)
        for f in F:
            triangles = [t for t in bd if t <= set(f)]
            assert len(triangles) == len(f)-2
            counts = Counter(frozenset(e) for t in triangles for e in combinations(t, 2))
            assert {e for e in counts if counts[e] == 1} == sides(f)
            assert set(counts.values()) <= {1, 2}
        hull_volume = sum(abs(det(f[0], f[i], f[i+1], min(V)))
                          for f in F for i in range(1, len(f)-1))
        assert volume == hull_volume
        for a, b in combinations(cells, 2):
            pair(a, b)
            stats["pairs"] += 1
        if test_order:
            assert all(len(a & b) == 3 for a, b in zip(cells, cells[1:]))
        else:
            for order in permutations(cells):
                assert any(len(a & b) != 3 for a, b in zip(order, order[1:]))
        if closed:
            assert len(cells) >= 3 and len(cells[-1] & cells[0]) == 3
        stats["cells"] += len(cells)
        return cells

    def contacts(R):
        w = list(map(frozenset, R["tetrahedra"]))
        p = R["apex"]
        assert all(p in t for t in w)
        if R["ports"]:
            u, v = map(frozenset, R["ports"])
            assert u != v and len(u) == len(v) == 2 and p not in u | v
            assert u <= w[0] and v <= w[-1]
            edges = Counter(e for t in w for e in sides(list(t-{p})))
            assert edges[u] == edges[v] == 1

    F = row["facets"]
    E = hull(vertices, F)
    triples = [frozenset(q) for q in combinations(vertices, 3) if sides(q) <= E]
    R = row["result"]
    if "section" not in row:
        for key in ("result", "marked", "other"):
            if key in row:
                info = row[key]
                contacts(info)
                mesh(vertices, F, info["tetrahedra"], info["cycle"])
        if row["name"] == "prisms":
            degrees = Counter(v for e in E for v in e)
            assert not triples and max(degrees.values()) >= 5
            assert min(sum(len(f)-2 for f in F if v in f) for v in vertices) >= 10
            assert R["cycle"] and row["other"]["cycle"]
            assert degrees[R["apex"]] == 3
            assert R["apex"] != row["other"]["apex"]
            assert R["apex"] == row["marked"]["apex"]
            assert len(row["marked"]["ports"]) == 2
        else:
            assert row["name"] == "books"
            assert len(triples) == 10
            assert {frozenset((0, 2)), frozenset((4, 6))} <= E
            assert all({0, 2} <= t or {4, 6} <= t for t in triples)
            assert not any(all(e <= t for t in triples) for e in E)
            assert sum(t not in [set(f) for f in F] for t in triples) == 6
    else:
        S = row["section"]
        T = frozenset(S)
        p = R["apex"]
        host = row["host"]
        old = frozenset.union(*map(frozenset, host))
        child = frozenset.union(*map(frozenset, row["cap"]))
        assert old & child == T and old | child == vertices
        assert all(det(*S, j)*det(*S, i) < 0 for j in old-T for i in child-T)
        hull(child, row["cap"]+[S])
        # Recover the host supports without assuming its boundary triangulation.
        supports = set()
        for tri in combinations(old, 3):
            vals = {i: det(*tri, i) for i in old}
            if min(vals.values())*max(vals.values()) == 0:
                supports.add(frozenset(i for i, x in vals.items() if x == 0))
        assert T in supports and all(len(f) == 3 for f in supports)
        host_F = [sorted(f) for f in supports]
        hull(old, host_F)
        mesh(old, host_F, host)
        assert set(host[1]) == T | {p}
        assert [set(t) & T for t in host[:1]+host[2:]] == list(map(set, row["marks"]))
        assert R["ports"][:len(row["marks"])] == row["marks"]
        flats = {e for e in sides(S) for f in row["cap"]
                 if e <= set(f) and det(*f[:3], p) == 0}
        assert flats == set(map(frozenset, row["flats"])) == sides(S)-E
        obstacle = row["name"] == "obstruction"
        if obstacle:
            assert row["labels"] == "abcpqrxy" and n == 8 and not flats
            mesh(vertices, F, row["before"], test_order=False)
            mesh(vertices, F, row["after"], test_order=False)
            text = "xpac pcar parq paqb pbqr pbcr ypbc".split()
            assert [{row["labels"][i] for i in cell} for cell in row["path"]] == list(map(set, text))
        else:
            assert len(flats) == int(row["name"].split("-")[1])
        cofaces = {frozenset(pair) for f in F for pair in combinations(f, 2)}
        additional = set()
        for a in combinations(sorted(child), 3):
            if frozenset(a) == T or any(set(a) <= set(f) for f in F):
                continue
            if sides(a) <= cofaces and sides(a) & E:
                additional.add(a)
        # The no-flat theorem has no minimality hypothesis.
        if obstacle:
            assert additional == {(0, 1, 5)}
        else:
            assert additional == (set() if flats else {(0, 2, 5), (0, 2, 7)})
        count = sum(t <= child and len(t - T) >= 2 for t in triples)
        assert count <= (1 if flats else 3)
        contacts(R)
        assert row["path"] == host[:1]+R["tetrahedra"]+host[2:]
        mesh(vertices, F, row["path"])
    return stats


def main():
    rows = loads(Path(__file__).with_name("examples.json").read_text())
    assert len(rows) == 8
    total = Counter()
    for row in rows:
        stats = verify(row)
        total.update(stats)
        print(row["name"], dict(stats), flush=True)
    print("total", dict(total))
    for kind in ("contact", "flat", "order", "volume"):
        bad = deepcopy(rows[-1])
        if kind == "contact":
            bad["marks"][0] = [0, 2]
        if kind == "flat":
            bad["flats"].pop()
        if kind == "order":
            for cells, i in [(bad["path"], 1), (bad["result"]["tetrahedra"], 0)]:
                cells[i], cells[i+2] = cells[i+2], cells[i]
        if kind == "volume":
            bad["points"][1] = bad["points"][2]
        try:
            verify(bad)
        except AssertionError:
            continue
        raise AssertionError(f"accepted bad {kind}")
    print("corrupted contact, flat list, order and coordinates rejected")


if __name__ == "__main__":
    main()
