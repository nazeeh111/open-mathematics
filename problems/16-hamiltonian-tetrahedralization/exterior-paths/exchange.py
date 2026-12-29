"""Exact local checks for Joining prescribed exterior paths.

Python 3.10+, standard library. Run with assertions enabled from this folder.
Capitals ABCD are central vertices, abcd the opposite tips, UVWXYZ
are exterior vertices in order AB,AC,BC,AD,BD,CD. A pair of capitals in
an augmented order denotes a contracted exterior path.
"""
from collections import Counter, defaultdict
from itertools import combinations, permutations
from math import prod

if not __debug__:
    raise RuntimeError("Run without -O.")

CENTER = "ABCD"
TIPS = "abcd"
CORE = CENTER + TIPS
PAIRS = ("AB", "AC", "BC", "AD", "BD", "CD")
APICES = dict(zip(PAIRS, "UVWXYZ"))
Q = dict(zip(CORE, [(5, 0, 0), (0, 5, 0), (0, 0, 0), (0, 0, 5),
                    (-1, 1, 2), (3, -1, 2), (3, 2, 1), (2, 2, -1)]))
P = {i: tuple(40 * t for t in p) for i, p in Q.items()}
P.update(dict(zip("UVWXYZ", [(100, 110, -5), (125, -5, -5), (-5, 130, -5),
                              (105, -10, 110), (-5, 125, 90), (-10, -5, 105)])))


def key(s):
    return "".join(sorted(s))


def subs(v, k):
    return (key(t) for t in combinations(v, k))


def det(p, q, r, s):
    x, y, z = [[a-b for a, b in zip(t, p)] for t in (q, r, s)]
    return sum(x[i] * (y[(i+1) % 3] * z[(i+2) % 3] - y[(i+2) % 3] * z[(i+1) % 3])
               for i in range(3))


def vol(points, t):
    assert len(t) == len(set(t)) == 4
    return det(*(points[i] for i in t))


def facets(points):
    assert all(vol(points, q) for q in subs(points, 4))
    return {f for f in subs(points, 3)
            if len({vol(points, f + x) > 0 for x in points if x not in f}) == 1}


def hull_volume(points, hull):
    anchor = min(points)
    return sum(abs(vol(points, face + anchor)) for face in hull if anchor not in face)


CONTACTS = {e: {e + i.lower() for i in CENTER if i not in e} for e in PAIRS}
BOUNDARY = set.union(*CONTACTS.values())
CAPS = {key(f + APICES[e]) for e in PAIRS for f in CONTACTS[e]}
OUTER = {key(p + f + v) for e, p in APICES.items()
         for v in e for f in TIPS if f.upper() not in e}


def conflicts(points):
    """Record minimal incompatible supports. The inputs here are in general position."""
    bad = set()
    for group in subs(points, 5):
        w = [(-1)**i * vol(points, group[:i] + group[i+1:]) for i in range(5)]
        a = frozenset(v for v, d in zip(group, w) if d > 0)
        b = frozenset(group) - a
        assert sorted((len(a), len(b))) == [2, 3]
        bad.add((a, b) if len(a) == 2 else (b, a))
    return bad


def mesh(points, faces, bad, cells):
    cells = [key(t) for t in cells]
    assert cells and len(set(cells)) == len(cells)
    owners = defaultdict(list)
    for t in cells:
        for f in subs(t, 3):
            owners[f].append(t)
    assert {x for x, y in owners.items() if len(y) == 1} == faces
    for f, around in owners.items():
        assert len(around) == (1 if f in faces else 2)
        if len(around) == 2:
            assert prod(vol(points, f + next(z for z in t if z not in f)) for t in around) < 0
    assert sum(abs(vol(points, t)) for t in cells) == hull_volume(points, faces)
    edges = {frozenset(s) for t in cells for s in subs(t, 2)}
    triangles = {frozenset(f) for f in owners}
    assert all(e not in edges or f not in triangles for e, f in bad)
    return owners


def path(cells, order, contacts=None, extra=None):
    contacts = contacts or {}
    vertices = {key(t) for t in cells} | set(contacts)
    assert len(vertices) == len(cells) + len(contacts)
    assert vertices == set(order) and len(vertices) == len(order)
    for x, y in zip(order, order[1:]):
        if x in contacts and y in contacts:
            assert extra and {x, y} == set(extra)
        elif x in contacts or y in contacts:
            if y in contacts:
                x, y = y, x
            assert any(set(f) <= set(y) for f in contacts[x])
        else:
            assert len(set(x) & set(y)) == 3, (x, y)


def flip(points, cells, triangle, opposite):
    """The equality of volumes on the five vertices checks the circuit split."""
    x, y = opposite
    f = key(triangle)
    old = {key(f+x), key(f+y)}
    new = {key(side+opposite) for side in subs(f, 2)}
    assert old <= cells and new.isdisjoint(cells)
    assert all(vol(points, t) for t in new | old)
    assert sum(abs(vol(points, t)) for t in new) == sum(abs(vol(points, t)) for t in old)
    return (cells - old) | new

def arrow_test(points):
    sign = vol(points, CENTER)
    arrows = {(i, j) for i, x in enumerate(CENTER) for j in range(4)
              if i != j and sign * vol(points, TIPS[:j] + x + TIPS[j+1:]) > 0}
    cycle = any(all((v[i], v[(i + 1) % 4]) in arrows for i in range(4))
                for v in permutations(range(4)))
    return sign * vol(points, TIPS) < 0 and cycle


def transform(new, letters):
    mapping = dict(zip(CORE, new + new.lower()))
    for e, v in APICES.items():
        mapping[v] = APICES[key(mapping[i] for i in e)]
    return "".join(mapping[i] for i in letters)


def positive():
    p = dict(zip(CORE, [(8, 0, 0), (0, 8, 0), (0, 0, 8), (0, 0, 0),
                        (-1, 5, 2), (2, -1, 5), (2, 2, -1), (5, 2, 2)]))
    assert facets(p) == BOUNDARY and arrow_test(p)
    words = (("ABac", 1, 4), ("ABad", -1, 4), ("BDac", 1, 2),
             ("Babd", 1, 4), ("abcd", -1, 1))
    cells = []
    for word, expected, copies in words:
        for _ in range(copies):
            assert expected * vol(p, word) * vol(p, CENTER) > 0
            cells.append(key(word))
            word = transform("BCDA", word)
            expected = -expected
    mesh(p, BOUNDARY, conflicts(p), cells)
    assert len({e for t in cells for e in subs(t, 2)}) == 28
    order = "AC ACbd BCbd BC BCab Babd ABad AB ABac Aacd ADcd AD ADbd Dbcd abcd Cabc CDbc CD CDac BDac BD"
    path(cells, order.split(), CONTACTS)
    print("Positive type: all 15 signs, 28 edges and the 21-node order passed.")


def sharpness(six):
    words = "ABCb ABDb BCDb ABCd ABDc BCDa AC AD CD AB BD BC".split()
    symbols = dict(zip("uvwUVW123456", words))
    assert six == set(words[:6])
    tests = [
        ("56", "", "u1U4V2vwW3"),
        ("6", "", "u1U4V2vw3W5"),
        ("3", "", "1uwv2V4U6W5"),
        ("", "12", "u12vw3W5V4U6"),
        ("", "45", "u1U45V2vw3W6"),
        ("", "14", "u14U6W5V2vw3"),
        ("", "15", "u15V4U6W3wv2")]
    for omit, add, route in tests:
        c = {e: f for e, f in CONTACTS.items() if e not in {symbols[k] for k in omit}}
        path(six, [symbols[k] for k in route], c, [symbols[k] for k in add])
    print("All seven deletion and extra-edge rows passed.")


def probes():
    pts = [(11, 7, -1, 4), (3, 6, -1, 3), (13, 3, 1, 5), (9, -1, 5, 3),
           (11, 3, 7, 4), (4, -1, 8, 3), (-1, 2, 5, 3), (-1, 5, 7, 4),
           (4, 3, 4, 2)]
    rows = ["0123 0124 0125 0126 0127", "0123 0234 0235 0236 0237",
            "0134 0135 0136 0137 1234 1235 1236", "0157 1245 1257 1345 1357 1567",
            "0147 1247 1347 1457 1467", "0357 1357 2357 3457 3567",
            "0367 1356 1367 2356 2367 3467", "0267 1246 1267 2346 2367 2567",
            "0247 1247 2347 2457 2467"]
    count = Counter()
    for (x, y, z, scale), row in zip(pts, rows):
        r = {k: tuple(a * scale for a in v) for k, v in Q.items()}
        r["o"] = (x, y, z)
        assert len(row.split()) == len(set(row.split()))
        for s in row.split():
            t = key("dABCcbaD"[int(d)] for d in s)
            assert all(vol(r, t) * vol(r, t[:j] + "o" + t[j+1:]) > 0 for j in range(4))
            count[t] += 1
    for t in subs(CORE, 4):
        cnt = sum(bool(f.intersection(subs(t, 3))) for f in CONTACTS.values())
        assert count[t] == min(2, cnt)
    assert sum(count.values()) == 50 and Counter(count.values()) == {1: 42, 2: 4}
    print("Nine interior points: 50 strict charges on 70 possible cells passed.")

def main():
    positive()
    probes()
    assert facets(Q) == BOUNDARY and not arrow_test(Q)
    base = set("ABCD ABCd ABDc ACDb BCDa".split())
    six = flip(Q, base, "ACD", "Bb")
    seven = flip(Q, six, "ABD", "bc")
    for cells in (base, six, seven):
        mesh(Q, BOUNDARY, conflicts(Q), cells)
    sharpness(six)
    path(seven, "ABCd ABCb ABbc ADbc BDbc BCDb BCDa".split())
    assert facets(P) == OUTER
    bad = conflicts(P)
    mesh(P, OUTER, bad, base | CAPS)
    xyz = seven - {"ABCd"} | {"ABCU", "ACUd", "BCUd"}
    for exit_side, w in [
            ("ABU", "X ADbc ABbc U ABCU ABCb V ACUd BCUd W BCDa Y BDbc BCDb Z"),
            ("AUd", "X ADbc ABbc U ACUd V ABCb ABCU BCUd W BCDa Y BDbc BCDb Z")]:
        revised = {v: CONTACTS[e] for e, v in APICES.items()}
        revised["U"] = {"ABc", exit_side}
        path(xyz, w.split(), revised)
    plain = "ADXc ADXb ADbc ABbc ABUc ABCU ABCb ACVb ACVd ACUd BCUd BCWd BCWa BCDa CDZa CDZb BCDb BDbc BDYc BDYa"
    tried = set()
    for labels in permutations(CENTER):
        def rename(s):
            return key(transform("".join(labels), s))
        initial = {rename(t) for t in seven} | CAPS
        mesh(P, OUTER, bad, initial)
        result = flip(P, initial, rename("ABd"), rename("CU"))
        mesh(P, OUTER, bad, result)
        order = [rename(s) for s in plain.split()]
        path(result, order)
        assert CAPS - result == {rename("ABUd")} and len(order) == 20
        tried.add(rename("ABUd"))
    assert tried == CAPS
    print("Two continuation rules and 24 labeled 20-cell paths passed.")
    print("Each of the twelve exterior cells can be the only one lost.")


if __name__ == "__main__":
    main()
