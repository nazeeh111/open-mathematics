"""Check the local geometry, omissions, reinsertions and changes of the apex.

Python 3.10 or newer, standard library. Use python3 -B check.py.
"""
from collections import Counter
from itertools import combinations

import template as z

if not __debug__:
    raise RuntimeError("Run without -O.")

# Outer contacts 0, 1, 2 come from the directed rim edges of the triangulated cap.
CONTACTS = [(0, 1), (1, 2), (0, 2)]
ROWS = {
    (0, 1): "0 3 2 5 7 10 13 14 17 16 19 20 18 15 11 8 9 12 6 4 1",
    (0, 2): "0 3 8 9 12 13 14 17 16 19 20 18 15 11 7 10 6 4 1 5 2",
    (1, 2): "1 4 0 3 8 9 12 6 10 13 14 17 16 19 20 18 15 11 7 5 2",
    (0, None): "0 4 1 5 2 3 8 11 7 10 6 12 13 14 17 20 18 15 19 16 9",
    (1, None): "1 4 0 3 2 5 7 10 6 12 13 14 17 16 19 20 18 15 11 8 9",
    (2, None): "2 3 0 4 1 5 7 10 6 12 13 14 17 16 19 20 18 15 11 8 9",
}
ACTIVE = [11, 5, 6, 12, 13, 7, 2, 0, 3, 8, 14, 20, 26, 32, 33, 39,
          38, 31, 25, 19, 24, 18, 23, 28, 35, 36, 29, 30, 37, 42, 43,
          41, 40, 34, 27, 22, 17, 21, 16, 15, 9, 4, 10]


def make():
    d = z.Disk()
    front = z.Layer(d, z.RIM, False)
    middle = z.Layer(d, front.inner, True)
    t = z.Template(z.Disk(), z.RIM, 512, 4)
    d.faces.remove(middle.faces[3])
    rim = (middle.outer[0], middle.inner[2], middle.inner[0])
    d.core = z.Copy(d, t, rim, 2**128)
    back = z.Layer(d, middle.inner, False)
    d.faces.add(back.hole)
    d.macro = front.faces + middle.faces + back.faces + [back.hole]
    assert z.simplex(*rim) == d.macro[9]
    d.walls, d.repairs, d.charged, d.region, d.blocked = z.check_assembly(d)
    d.points, d.heights = z.lift(d, d.walls)
    d.apex = d.core.labels[t.patches[0].ids[3]]
    d.five = d.core.translate(t.t[5])
    d.one = d.core.translate(t.t[1])
    d.side = z.common(d.five, d.one)
    return d


def local_counts(d):
    z.old_checks()
    assert len(d.pos) == 124 and len(d.faces) == 243
    assert len(d.region) == 224 and len(d.charged) == 130
    assert d.apex == 33 and d.side == (3, 10)
    edges = z.incidence(d.faces)
    degree = Counter(i for e in edges for i in e)
    assert min(degree.values()) == 4 and max(degree.values()) == 33
    assert all(degree[i] == 4 for i in (*z.RIM, d.apex))
    assert all(not (set(f) & set(z.RIM)) for e in d.charged for f in edges[e])
    assert all(not (set(f) & set(z.RIM)) for f in d.core.faces)
    assert all(d.heights[i] > 0 for i in range(3, 124)) and not any(d.heights[:3])
    assert set().union(*(set(z.T[j]) for j in z.U)) == set(range(24))
    core = d.core.template
    assert set(core.patches) == set(z.U)
    assert all(not set.intersection(*(set(f) for f in patch.triangles))
               for patch in core.patches.values())
    for p in {d.apex, -1}:
        for f in d.faces:
            if p not in f:
                assert z.orient(d.points, f, p)
    print("Maximum degree", max(degree.values()), "active apex", d.apex)
    print("Charged walls", len(d.charged), "away from all three outer corners")


def own_order(d, repaired):
    """The order on the core after deleting the star of the new apex."""
    c = d.core
    m = c.template
    assert sorted(ACTIVE + [1]) == list(range(44))
    assert all(b in z.G[a] for a, b in z.cycle_edges(ACTIVE))
    result = []
    for i in range(1, len(ACTIVE)):
        j = ACTIVE[i]
        a = z.common(m.t[j], m.t[ACTIVE[i-1]])
        b = z.common(m.t[j], m.t[ACTIVE[(i+1) % len(ACTIVE)]])
        if j == 0:
            patch = m.patches[0]
            assert {k for k in patch.ids if patch.ids[k] in a} == {0, 1}
            assert {k for k in patch.ids if patch.ids[k] in b} == {0, 2}
            row = [patch.face(word) for word in "016 146 145 125 025".split()]
            assert set(row) == {f for f in patch.triangles if patch.ids[3] not in f}
            result.extend([z.cone(f) for f in row])
        elif j == 5 and repaired:
            u, v = z.other(m.t[5], m.t[1]), z.other(m.t[1], m.t[5])
            edge = z.common(m.t[1], m.t[5])
            result.extend([z.simplex(-1, z.other(a, (u,)), u, v),
                           z.simplex(*edge, u, v),
                           z.simplex(-1, z.other(b, (u,)), u, v)])
        elif j in m.patches:
            result.extend(m.patches[j].route(a, b))
        else:
            result.append(z.cone(m.t[j]))
    return [c.translate(t) for t in result]


def cap_order(d, role, contacts, repaired):
    if contacts not in ROWS:
        return cap_order(d, role, contacts[::-1], repaired)[::-1]
    a, b = contacts
    assert (b is None) == (role == "end")
    indices = list(map(int, ROWS[contacts].split()))
    assert sorted(indices) == list(range(21))
    assert indices[0] == a and indices[-1] == (b if b is not None else 9)
    faces = [d.macro[j] for j in indices]
    assert all(len(z.common(f, g)) == 2 for f, g in zip(faces, faces[1:]))
    j = indices.index(9)
    entry = z.common(faces[j], faces[j-1])
    exit_ = z.common(faces[j], faces[j+1]) if b is not None else None
    if role == "own":
        assert entry == z.simplex(*d.core.rim[:2])
        assert exit_ == z.simplex(d.core.rim[0], d.core.rim[2])
        inner = own_order(d, repaired)
    else:
        inner = z.section_order(d.core, entry, exit_, not repaired)
    order = [z.cone(f) for f in faces[:j]] + inner + [z.cone(f) for f in faces[j+1:]]
    p = d.apex if role == "own" else -1
    return [z.simplex(*(p if i == -1 else i for i in t)) for t in order]


def changes(d, role):
    if role == "end":
        return []
    if role == "own":
        return [((d.apex, *d.side), (z.other(d.five, d.one), z.other(d.one, d.five)))]
    a, b, c, f, w = d.core.flip_sites()
    return [((-1, a, b), (f, w)), ((-1, a, f), (c, w))]


def check_state(d, role):
    p = d.apex if role == "own" else -1
    faces = {f for f in d.faces if p not in f}
    initial = {z.simplex(p, *f) for f in faces}
    final = set(initial)
    for f, tips in changes(d, role):
        z.change(final, f, tips, d.points)
    step = {"end": 0, "own": 1, "far": 2}[role]
    assert len(final) - len(initial) == step == sum(p not in t for t in final)
    assert len(initial - final) == [0, 2, 3][step]
    for cells in (initial, final):
        inc = z.incidence(cells)
        boundary = faces | {z.simplex(p, *e) for e in z.subfaces(z.RIM)}
        if role == "own":
            boundary = d.faces | {z.simplex(p, *e) for e in z.subfaces(z.RIM)}
        assert {f for f, ts in inc.items() if len(ts) == 1} == boundary
        for f, ts in inc.items():
            vals = [z.orient(d.points, f, z.other(t, f)) for t in ts]
            assert all(vals) and len(vals) in (1, 2)
            if len(vals) == 2:
                assert vals[0] * vals[1] < 0
    absent = set(z.incidence(initial)) - set(z.incidence(final))
    assert absent == {z.simplex(*f) for f, _ in changes(d, role)}
    blocked = set()
    for f in absent:
        e = tuple(i for i in f if i != p)
        a, b = [z.other(t, f) for t in z.incidence(initial)[f]]
        if z.orient(d.points, (p, a, b), e[0]) * z.orient(d.points, (p, a, b), e[1]) > 0:
            blocked.add(e)
    assert blocked == (d.repairs if role == "far" else set())
    if role == "far":
        missed = d.core.translate(d.core.template.t[15])
        assert missed in d.blocked
    elif role == "own":
        missed = d.one
    for contacts in ROWS:
        if (role == "end") != (contacts[1] is None):
            continue
        for repaired in (False, True):
            order = cap_order(d, role, contacts, repaired)
            goal = final if repaired else initial
            if not repaired and role != "end":
                goal = initial - {z.simplex(p, *missed)}
            assert len(order) == len(goal) and set(order) == goal
            assert all(len(z.common(s, t)) == 3 for s, t in zip(order, order[1:]))
            assert {p, *CONTACTS[contacts[0]]} <= set(order[0])
            if role != "end":
                assert {p, *CONTACTS[contacts[1]]} <= set(order[-1])
    print(role, "cones", len(initial), "cells", len(final), "lost cones",
          len(initial - final), "lost walls", len(absent), "blocked", len(blocked))


if __name__ == "__main__":
    disk = make()
    local_counts(disk)
    for mode in ("end", "own", "far"):
        check_state(disk, mode)
