"""Exact geometric checks for the examples in Joining cycles at a convex polygon.

Run python3 replay.py with assertions enabled. There are no dependencies or
writes. Single characters name vertices, and a sorted string names a simplex.
"""
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import prod


def norm(letters):
    return "".join(sorted(letters))


def sides(cell):
    return tuple("".join(f) for f in combinations(cell, 3))


def adjacent_pairs(order):
    return zip(order, order[1:] + order[:1])


def area(a, b, c):
    return ((b[0] - a[0]) * (c[1] - a[1]) -
            (b[1] - a[1]) * (c[0] - a[0]))


def faces_of(cells):
    incident = defaultdict(list)
    for cell in cells:
        for face in sides(cell):
            incident[face].append(cell)
    return incident


def boundary(incident):
    return {f for f, cells in incident.items() if len(cells) == 1}


def geometry(row, initial):
    """Enumerate the hull and return exact predicates for this input."""
    assert "p" not in row and all(h > 0 for _, _, h in row.values())
    vertices = norm("p" + "".join(row))
    height = {v: h for v, (_, _, h) in row.items()}
    height["p"] = 1

    @lru_cache(None)
    def det(a, b, c, d):
        # Rows (1, X, Y, h), except p = (0, 0, 0, 1).
        # Divide by the product of the heights for an affine determinant.
        f = (a, b, c, d)
        value = 0
        for i, v in enumerate(f):
            triple = f[:i] + f[i+1:]
            if "p" not in triple:
                value += (-1)**(i+1) * height[v] * area(*(row[j] for j in triple))
        return value

    def six_volume(cells):
        return sum(Fraction(abs(det(*t)), prod(height[i] for i in t)) for t in cells)

    facets = set()
    for f in combinations(vertices, 3):
        signs = {v: det(*f, v) for v in vertices}
        assert any(signs.values()), f
        if min(signs.values()) >= 0 or max(signs.values()) <= 0:
            facets.add(norm(v for v, d in signs.items() if not d))
    for i in vertices:
        owners = [set(f) for f in facets if i in f]
        assert len(owners) >= 3 and set.intersection(*owners) == {i}

    def separate(t, u):
        # Orient these weak separating planes in the same way. Their sum
        # is then strict at all noncommon vertices and zero at common ones.
        a, b = set(t), set(u)
        pending = a ^ b
        for f in combinations(sorted(a | b), 3):
            sa = [det(*f, i) for i in a]
            sb = [det(*f, i) for i in b]
            if ((min(sa) >= 0 and max(sb) <= 0) or
                    (max(sa) <= 0 and min(sb) >= 0)):
                pending = {i for i in pending if not det(*f, i)}
                if not pending:
                    return
        raise AssertionError((t, u, pending))

    def audit(cells):
        assert len(cells) == len(set(cells))
        assert set("".join(cells)) == set(vertices)
        assert all(len(set(t)) == 4 and t == norm(t) and det(*t) for t in cells)
        incident = faces_of(cells)
        seen = set()
        for f, uses in incident.items():
            assert len(uses) <= 2
            if len(uses) == 2:
                x, y = [next(iter(set(t) - set(f))) for t in uses]
                assert det(*f, x) * det(*f, y) < 0
            else:
                supporting = [g for g in facets if set(f) <= set(g)]
                assert len(supporting) == 1
                seen.add(supporting[0])
        assert seen == facets
        for t, u in combinations(cells, 2):
            separate(t, u)
        return incident

    incident = audit(initial)
    original_volume = six_volume(initial)

    def replay(flip_faces, expected):
        cells = set(initial)
        for face in flip_faces:
            f = norm(face)
            old = faces_of(cells)[f]
            assert len(old) == 2, f
            u, v = [next(iter(set(t) - set(f))) for t in old]
            # Each end lies strictly on the other side of f. The line
            # intersects its interior iff the three barycentric signs agree.
            assert det(*f, u) * det(*f, v) < 0
            signs = [det(u, v, a, b) for a, b in adjacent_pairs(f)]
            assert min(signs) > 0 or max(signs) < 0, (f, signs)
            assert all(u not in t or v not in t for t in cells)
            new = {norm(u + v + a + b) for a, b in adjacent_pairs(f)}
            assert boundary(faces_of(old)) == boundary(faces_of(new))
            assert six_volume(old) == six_volume(new)
            cells.difference_update(old)
            cells.update(new)
        assert cells == set(expected) and len(cells) == len(expected)
        assert six_volume(cells) == original_volume
        assert boundary(audit(cells)) == boundary(incident)

    return facets, incident, det, replay


def components(cells, edges):
    graph = {t: set() for t in cells}
    for t, u in edges:
        assert len(set(t) & set(u)) == 3
        graph[t].add(u)
        graph[u].add(t)
    assert all(len(n) == 2 for n in graph.values())
    unseen = set(cells)
    result = []
    while unseen:
        a, prev = min(unseen), None
        order, v = [], a
        while v in unseen:
            order.append(v)
            unseen.remove(v)
            prev, v = v, min(graph[v] - {prev})
        assert v == a
        result.append(order)
    return result


def switch(cover, old, passages):
    """Check the four contacts and build the resulting cyclic order."""
    owner = {t: i for i, cycle in enumerate(cover) for t in cycle}
    old = set(map(norm, old))
    assert old <= set(owner)
    outside = set(owner) - old
    passages = [tuple(map(norm, p)) for p in passages]
    new = [t for path in passages for t in path]
    assert len(set(new)) == len(new) and outside.isdisjoint(new)
    edges, ports = [], {}
    for cycle in cover:
        for t, u in adjacent_pairs(cycle):
            if t in outside and u in outside:
                edges.append((t, u))
            elif (t in outside) ^ (u in outside):
                port = norm(set(t) & set(u))
                assert port not in ports
                ports[port] = t if t in outside else u
    assert len(ports) == 4
    for path in passages:
        sources = []
        edges.extend(zip(path, path[1:]))
        for t in dict.fromkeys((path[0], path[-1])):
            contacts = [f for f in sides(t) if f in ports]
            assert len(contacts) == (2 if len(path) == 1 else 1)
            for f in contacts:
                neighbor = ports.pop(f)
                edges.append((t, neighbor))
                sources.append(owner[neighbor])
        assert sorted(sources) == [0, 1]
    assert not ports
    order, = components(outside | set(new), edges)
    return order


def singleton_order(cover, C):
    """Expand the outside cycle in place, respecting both old contacts."""
    outer, = [cycle for cycle in cover if "x" not in cycle[0]]
    order = []
    for i, t in enumerate(outer):
        if len(set(t) & set(C)) == 1:
            order.append(t)
            continue
        v, = set(t) & set(C) & set(outer[i-1])
        a, = (set(t) & set(C)) - {v}
        y, = set(t) - set(C) - {"p"}
        assert set(t) & set(outer[(i+1) % len(outer)]) == {"p", a, y}
        order.extend(map(norm, ("px"+v+y, v+a+"x"+y, "px"+a+y)))
    assert len(components(order, adjacent_pairs(order))) == 1
    return order


def side_count(inside, C, tree, A):
    """Reconstruct the links from the mesh and evaluate both lower bounds."""
    link = {x: {} for x in C + tree}
    for t in inside:
        a, b, c = t.replace("p", "")
        if A(a, b, c) < 0:
            b, c = c, b
        for x, y, z in ((a, b, c), (b, c, a), (c, a, b)):
            assert y not in link[x]
            link[x][y] = z

    eligible, flexible, assigned = set(), set(), set()
    for i, v in enumerate(C):
        c, a = C[i-1], C[(i+1) % len(C)]
        # The inside list from c to a runs clockwise.
        prev = {z: y for y, z in link[v].items()}
        q = [c]
        while q[-1] != a:
            q.append(prev[q[-1]])
            assert len(q) <= len(tree)+2
        assert len(q) == len(prev)+1
        inner = q[1:-1]
        assert inner and set(inner) <= set(tree)

        def tests(endpoint):
            return [A(s, t, v) * A(s, t, endpoint) > 0
                    for s, t in zip(inner, inner[1:])]
        left, right = tests(c), tests(a)
        if left and left[0]:
            eligible.add((v, c))
        if right and right[-1]:
            eligible.add((v, a))
        if any(all(left[:r]) and all(right[r:]) for r in range(len(inner))):
            flexible.add(v)
        else:
            i = left.index(False)
            j = len(right)-1-right[::-1].index(False)
            assert i <= j
            for k in ([i] if left[0] else []) + ([j+1] if right[-1] else []):
                s, h, t = inner[k-1:k+2]
                assert h not in assigned
                assert link[h][s] == v and link[h][v] == t
                assert A(h, s, t) < 0
                assigned.add(h)

    good = {u+v for u, v in adjacent_pairs(C)
            if {u, v} <= flexible and ((u, v) in eligible or (v, u) in eligible)}
    L = B = E = Q = H = antipodal = 0
    reached = {tree[0]}
    for _ in tree:
        reached |= {y for x in reached for y in link[x] if y in tree}
    assert reached == set(tree)
    assert sum(len(set(link[x]) & set(tree)) for x in tree) == 2*(len(tree)-1)
    for x in tree:
        neighbors = set(link[x]) & set(tree)
        degree = len(neighbors)
        L += degree == 1
        B += degree >= 3
        E += degree <= 2 and len(link[x]) < 5
        for start in neighbors:
            run = []
            y = link[x][start]
            while y in C:
                run.append(y)
                assert len(run) <= len(C)
                y = link[x][y]
            assert run and y in tree
            Q += min(2, len(run)-1)
            H += degree == 1 or A(x, start, y) < 0
            antipodal += degree == 1 and len(run) == 3 and not A(x, start, run[1])
    degree_bound, bound = L-B-E, Q-H-antipodal
    assert degree_bound <= bound <= len(good)
    return degree_bound, bound, good, assigned


def instance(mode):
    """Rows use projected coordinates and positive heights, including shifts."""
    if mode == "charge":
        xy = [(0,-10), (8,-1), (9,6), (6,11), (0,13), (-6,11),
              (-9,6), (-8,-2), (-4,2), (0,-4), (4,-3)]
        heights = [-1, 2, 2, 0, -1, -2, 2, 3, -2, -2, -1]
        outer = [(17,-15), (23,-3), (20,12), (7,22),
                 (-7,22), (-20,12), (-23,-3), (-16,-16)]
        C, Y, tips = "vabdefgc", "01234567", "ttthhsss"
        row = {v: (*pt, h+3) for v, pt, h in zip(C+"sht", xy, heights)}
        row.update({str(i): (*pt, 1003) for i, pt in enumerate(outer)})
        faces = ["vhs", "vth", "dht", "fsh"]
    elif mode in ("low", "antipodal", "singleton"):
        C, Y = "wazl", "0123"
        row = {"w": (-4,-4,11), "a": (4,-4,11), "z": (4,4,11), "l": (-4,4,11),
               "0": (0,-12,101), "1": (12,0,101), "2": (0,12,101), "3": (-12,0,101)}
        if mode == "singleton":
            row.update(x=(0,0,1))
            faces, tips = [], "xxxx"
        else:
            b = 2 if mode == "antipodal" else 1
            row.update(x=(2,-b,1), u=(-2,b,1))
            faces, tips = ["xuw", "xuz"], "xxuu"
    else:
        C, Y, tips = "wabzrl", "012345", "xxxuuu"
        faces = ["xuw", "xuz"]
        if mode in ("locked", "long", "flat-lock"):
            # In the paper w,a,b,z,r,l are v_0,...,v_5 and x,u are t,s.
            row = {"x": (1,0,0), "u": (-1,0,0),
                   "w": (10,-3,3), "a": (7,6,7), "b": (0,10,11),
                   "0": (24,-8,40), "1": (19,17,62), "2": (-1,21,48)}
            for i, j in zip("wab012", "zrl345"):
                r, s, h = row[i]
                row[j] = (-r, -s, h)
            if mode == "long":
                row = {v: (r, s, 4*h) for v, (r, s, h) in row.items()}
                row["j"] = (22,5,213)
        else:
            row = {"x": (0,2,0), "u": (0,5,1),
                   "w": (-20,20,10), "a": (-10,0,3), "b": (10,0,3),
                   "z": (20,20,10), "r": (10,30,12), "l": (-10,30,12)}
            outer = [(-27,2), (0,-10), (27,2), (21,36), (0,45), (-21,36)]
            if mode == "tangent":
                outer[0] = (-27,0)
            if mode == "both":
                outer[0] = (-30,11)
            row.update({str(i): (*pt, 1000) for i, pt in enumerate(outer)})
            if mode == "marked":
                row["j"] = (-14,-5,1000)
            if mode == "pentagon":
                row.update(j=(-18,-2,999), k=(-9,-6,999))
        row = {v: (r, s, h+1) for v, (r, s, h) in row.items()}
        if mode == "flat-lock":
            row = {v: (r, s, 31*h + (2 if v == "x" else 0))
                   for v, (r, s, h) in row.items()}

    for i, (v, b) in enumerate(adjacent_pairs(C)):
        faces.extend([v+b+tips[i], v+b+Y[i]])
        if mode == "pentagon" and v == "a":
            faces.extend(["a0j", "ajk", "ak1"])
        elif mode in ("long", "marked") and v == "a":
            faces.extend(["a0j", "aj1"])
        else:
            faces.append(v + Y[i-1] + Y[i])
    rim = Y
    if mode in ("long", "marked"):
        rim = Y.replace("01", "0j1")
    if mode == "pentagon":
        rim = Y.replace("01", "0jk1")
    cells = sorted(norm("p"+f) for f in faces)
    return row, cells, C, rim, tips, Y


def construct_annulus(row, cells, C, tips, Y, flat):
    """Discard Y. Reconstruct it from the product proof at these two lifts."""
    q = {v: point for v, point in row.items() if v not in Y}
    inside = [t.replace("p", "") for t in cells if set(t).isdisjoint(Y)]
    edges = list(adjacent_pairs(C))

    def A(a, b, c):
        return area(q[a], q[b], q[c])

    def plane(triangle, v):
        a, b, c = triangle
        return ((A(b, c, v)*q[a][2] + A(c, a, v)*q[b][2] + A(a, b, v)*q[c][2])
                / Fraction(A(a, b, c)))

    alpha = [A(a, b, tips[i]) for i, (a, b) in enumerate(edges)]
    beta = [A(a, b, tips[(i+1) % len(C)]) for i, (a, b) in enumerate(edges)]
    ratios = [Fraction(b, a) for a, b in zip(alpha, beta)]
    assert prod(ratios) < 1

    def circuit(start):
        values = []
        for i in range(len(C)):
            start = 1 + ratios[i-1] * start
            values.append(start)
        return values

    start = circuit(0)[-1] / (1-prod(ratios))
    z = circuit(start)
    assert z[-1] == start
    eps = 1 / (2*max(z))
    # lambda = 1 and M = 10000 suffice for these particular disks.
    for i, (a, b) in enumerate(edges):
        x, y = tips[i], Y[i]
        c = -1 / z[i]
        wprev = z[i-1] / alpha[i-1]
        d = (-(1-eps)/wprev - c*beta[i-1]) / A(C[i-1], a, b)
        assert c < 0 and d < 0
        q[y] = tuple(q[a][j] + d*(q[b][j]-q[a][j]) + c*(q[x][j]-q[a][j])
                     for j in range(2))
        q[y] += (plane(a+b+x, y)+10000,)
        assert A(b, x, a) > 0 and A(x, y, a) > 0 and A(y, b, a) > 0
    for a, b in adjacent_pairs(Y):
        assert all(A(a, b, v) > 0 for v in q if v not in (a, b))
    triangles = inside[:]
    for i, (a, b) in enumerate(edges):
        triangles.extend([a+b+Y[i], a+Y[i-1]+Y[i]])
    flat_faces = set()
    for t in triangles:
        equality = set(t)
        for v in q:
            if v in t:
                continue
            slack = q[v][2] - plane(t, v)
            assert slack >= 0
            if slack == 0:
                assert t in inside
                equality.add(v)
        if len(equality) > 3:
            flat_faces.add(norm(equality))
    assert flat_faces == ({"buxz"} if flat else set())


def check(mode):
    row, cells, C, rim, tips, Y = instance(mode)
    facets, incident, det, replay = geometry(row, cells)
    nonsimplicial = {f for f in facets if len(f) > 3}
    expected = {"pentagon": {"01jkp"}, "flat-lock": {"buxz"}}
    assert nonsimplicial == expected.get(mode, set())

    def A(a, b, c):
        return area(row[a], row[b], row[c])

    tree = norm(set(row) - set(C+rim))
    assert tree == norm(set(tips))  # Holds in these fixtures.
    for boundary_sites, inner in [(C, tree), (rim, C)]:
        for a, b in adjacent_pairs(boundary_sites):
            assert all(A(a, b, v) > 0 for v in inner)
            minimum = 0 if mode == "pentagon" and boundary_sites == rim else 1
            assert all(A(a, b, v) >= minimum for v in boundary_sites if v not in (a, b))
    inside = [t for t in cells if set(t) & set(tree)]
    annulus = [t for t in cells if set(t) & set(rim)]
    assert len(inside) + len(annulus) == len(cells)
    assert all(set(t) & set(C) for t in cells)
    assert set(inside).isdisjoint(annulus)
    assert {f for f in boundary(incident) if "p" in f} == {
        norm("p"+a+b) for a, b in adjacent_pairs(rim)}
    for i, (a, b) in enumerate(adjacent_pairs(C)):
        assert set(incident[norm("p"+a+b)]) == {
            norm("p"+a+b+tips[i]), norm("p"+a+b+Y[i])}
    required = {a+b for t in cells for a, b in combinations(t.replace("p", ""), 2)
                if a in C or b in C}
    missing = {e for e in required if sum(set(e) <= set(f) for f in facets) != 2}
    assert missing == ({"xz"} if mode == "flat-lock" else set())

    selected = [tuple(ts) for f, ts in incident.items()
                if "p" in f and len(set(f) & set(C)) == 1]
    cover = components(cells, selected)
    assert {frozenset(c) for c in cover} == {frozenset(inside), frozenset(annulus)}
    assert len(cover) == 2
    sizes = sorted(map(len, cover))
    if mode == "singleton":
        after = singleton_order(cover, C)
        flips = ["p"+a+b for a, b in adjacent_pairs(C)]
        counts = "       -"
    else:
        degree, bound, good, assigned = side_count(inside, C, tree, A)
        counts = f"{degree:2} {bound:2} {len(good):2}"
        if mode == "antipodal":
            assert degree == bound == 0 and not good
            print(f"{mode:12} {len(row)+1:2}   {str(sizes):>8}   --    {counts}")
            return
        if mode == "low":
            assert (degree, bound, good) == (0, 2, {"wa", "zl"})
        else:
            assert degree >= 2

    if mode in ("locked", "long", "flat-lock"):
        alpha, beta = [], []
        owner = {t: i for i, comp in enumerate(cover) for t in comp}
        links = {f for f, ts in incident.items()
                 if len(ts) == 2 and owner[ts[0]] != owner[ts[1]]}
        assert links == {norm("p"+a+b) for a, b in adjacent_pairs(C)}
        for i, (a, b) in enumerate(adjacent_pairs(C)):
            x, y = tips[i], Y[i]
            alpha.append(A(a, b, x))
            beta.append(A(a, b, tips[(i+1) % len(C)]))
            # a lies strictly inside b x y.
            assert A(b, x, a) > 0 and A(x, y, a) > 0 and A(y, b, a) > 0
        assert (prod(alpha), prod(beta)) == (258535639296, 195307428096)
        assert prod(alpha)*93**2 == prod(beta)*107**2
        if mode == "locked":
            assert len(facets) == 26
            assert all(det(*t) for t in combinations("p"+"".join(row), 4))
            degrees = {i: len(set("".join(f for f in facets if i in f)) - {i})
                       for i in "p"+"".join(row)}
            assert min(degrees.values()) == 5
        assert A("w", "a", "1") == -141
        common = ["pxwa", "pxab", "paw0", "pab1"]
        second = ["pxab", "pab1"]
        if mode == "long":
            old = common + ["pa0j", "paj1"]
            first = ["pxwa", "paw1", "pwj1", "awj1", "aw0j", "pw0j"]
            flips = ["pa0", "paj"]
        else:
            old = common + ["pa01"]
            first = ["pxwa", "paw1", "aw01", "pw01"]
            flips = ["pa0"]
    elif mode == "charge":
        assert assigned == {"h"} and "de" in good
        assert all(A("h", a, b) > 0 for a, b in ["sv", "vt", "td", "de", "ef", "fs"])
        assert A("s","h","c") * A("s","h","v") > 0
        assert A("h","t","c") * A("h","t","v") < 0
        assert A("h","t","a") * A("h","t","v") < 0
        assert A("t","h","d") * A("t","h","e") > 0
        assert A("b","d","3") < 0
        old = ["pdbt", "pdth", "pdhe", "pdb2", "pd23", "pde3"]
        first = ["pdbt", "pdb3", "db23", "pb23"]
        second = ["phte", "dthe", "pdte", "pde3"]
        flips = ["pdh", "pd2"]
    elif mode == "both":
        assert "wa" in good and A("l", "w", "0") < 0
        assert A("u", "x", "a") * A("u", "x", "w") > 0
        old = ["pwlu", "pwux", "pwxa", "pwl5", "pw50", "pwa0"]
        first = ["pwlu", "pwl0", "wl50", "pl50"]
        second = ["puxa", "wuax", "pwua", "pwa0"]
        flips = ["pwx", "pw5"]
    elif mode != "singleton":
        assert "wa" in good
        assert A("l", "w", "0") >= 0 and A("a", C[2], "0") >= 0
        assert (A("a", C[2], "0") == 0) == (mode == "tangent")
        assert A("u", "x", "a") * A("u", "x", "w") > 0
        old = ["pwux", "pwxa", "pwa0"]
        first = ["pwu0"]
        second = ["puxa", "wuax", "wau0", "pau0"]
        flips = ["pwx", "pwa"]

    if mode != "singleton":
        after = switch(cover, old, [first, second])
    replay(flips, after)
    if mode == "marked":
        # Cut this actual step of the new cycle. Its owners are the two
        # distinct cells with the specified rim faces p0j and pj1.
        owners = {norm("pa0j"), norm("paj1")}
        assert any(set(edge) == owners for edge in selected)
        assert any({t, u} == owners for t, u in adjacent_pairs(after))
        for f in ("p0j", "pj1"):
            assert len(incident[norm(f)]) == 1 and incident[norm(f)][0] in owners
    print(f"{mode:12} {len(row)+1:2}   {str(sizes):>8}   {len(after):2}    {counts}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    print("Case          n      before   new    D  R  G")
    for case in ["locked", "long", "turn", "tangent", "both", "pentagon",
                 "charge", "marked", "low", "singleton", "flat-lock", "antipodal"]:
        check(case)
