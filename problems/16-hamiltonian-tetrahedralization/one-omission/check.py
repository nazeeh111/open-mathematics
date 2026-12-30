#!/usr/bin/env python3
"""Verify the pentagon certificates and assemble the two marked orders."""
from argparse import ArgumentParser
from collections import defaultdict, deque
from itertools import combinations
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

GAP = frozenset("abc")
ARMS = dict(X="ab", Y="bc", Z="ca")
CAP = {
    "14": ("1 RSv MRS MRf Mfg dfg dgl dlw drw dfr Rfr Rrv rvw uvw luw Llu Lgl LMg LMT LTu 4",),
    "1234": ("1 RSv MRS 2",
             "3 LMT LMg Lgl dgl dlw drw dfr dfg Mfg MRf Rfr Rrv rvw uvw luw Llu LTu 4"),
    "0234": ("0 uvw luw dlw dgl dfg Mfg MRf Rfr dfr drw rvw Rrv RSv MRS 2",
             "3 LMT LMg Lgl Llu LTu 4"),
    "0312": ("0 uvw luw dlw dgl dfg Mfg LMg Lgl Llu LTu LMT 3",
             "1 RSv Rrv rvw drw dfr Rfr MRf MRS 2"),
}
ROWS = """14 1423 01110
1423 1423 01010
1423 12 01011
12 24 10111
1234 1234 01010
1234 23 10101
23 14 11011
0234 0312 10101
0312 0234 10101
0234 0134 11010
0134 0123 01101
0123 0124 01011
0312 0412 01011
0412 0423 10110
0423 01 11011
24 1234 10110
0124 0234 10110"""
TRANSFER = {(a, b): w for a, b, w in (line.split() for line in ROWS.splitlines())}


def edge(x, y):
    assert x != y
    return frozenset((x, y))


def triangle(x, y, z):
    t = frozenset((x, y, z))
    assert len(t) == 3
    return t


def consecutive(xs):
    return list(zip(xs, xs[1:] + xs[:1]))


def ports(frame):
    return [edge(a, b) for a, b in consecutive(frame)]


def matching(state):
    return {edge(i, j) for i, j in zip(state[::2], state[1::2])}


def selected_ports(frame, state):
    p = ports(frame)
    return {p[int(i)] for i in state}


def connected(G, start):
    found = {start}
    queue = [start]
    for v in queue:
        for w in G[v]:
            if w not in found:
                found.add(w)
                queue.append(w)
    return found


def trace(graph, state):
    """Verify a complete set of disjoint paths including all six strip cells."""
    ends = {x for x, nbrs in graph.items() if len(nbrs) == 1}
    assert ends == set(state)
    assert all(len(ns) == (1 if v in ends else 2) for v, ns in graph.items())
    covered = set()
    for pair in matching(state):
        part = connected(graph, next(iter(pair)))
        assert (part & ends) == pair and part.isdisjoint(covered)
        covered |= part
    assert covered == set(graph)


def verify_transfers():
    assert len(TRANSFER) == 17
    for (inner, outer), word in TRANSFER.items():
        graph = defaultdict(set)

        def join(x, y):
            assert x != y and y not in graph[x]
            graph[x].add(y)
            graph[y].add(x)

        for x in "ABCDEF":
            graph[x] = set()
        assert len(word) == 5 and set(word) <= {"0", "1"}
        for bit, a, b in zip(word, "ABCDE", "BCDEF"):
            if bit == "1":
                join(a, b)
        assert ("0" in inner) == ("0" in outer)
        for i, j in matching(inner):
            join("0ACDF"[int(i)], "0ACDF"[int(j)])
        for i in outer:
            if i != "0":
                join(i, "0ABEF"[int(i)])
        trace(graph, outer)


def incidence(faces):
    data = defaultdict(list)
    for t in faces:
        for e in combinations(t, 2):
            data[frozenset(e)].append(t)
    return data


def dual(faces):
    G = {t: set() for t in faces}
    for incident in incidence(faces).values():
        assert len(incident) in (1, 2)
        if len(incident) == 2:
            f, g = incident
            G[f].add(g)
            G[g].add(f)
    return G


def distances(G, start, omit=None):
    d = {start: 0}
    todo = deque([start])
    while todo:
        u = todo.popleft()
        for v in G[u]:
            if v not in d and v != omit:
                todo.append(v)
                d[v] = d[u] + 1
    return d


def check_sphere(faces):
    """Check the links, Euler characteristic and all cycles of lengths 3,4."""
    incident = incidence(faces)
    assert all(len(fg) == 2 for fg in incident.values())
    G = defaultdict(set)
    links = defaultdict(lambda: defaultdict(set))
    for t in faces:
        for x in t:
            a, b = t - {x}
            G[x].update([a, b])
            links[x][a].add(b)
            links[x][b].add(a)
    assert len(G) - len(incident) + len(faces) == 2
    assert connected(G, "a") == set(G)
    for x, L in links.items():
        assert set(L) == G[x] and connected(L, next(iter(L))) == G[x]
        assert all(len(nbrs) == 2 for nbrs in L.values())
        assert len(G[x]) >= 5
    for a, b in combinations(G, 2):
        common = G[a] & G[b]
        if a in G[b]:
            assert len(common) == 2
            assert all(triangle(a, b, c) in faces for c in common)
        else:
            assert all(c in G[d] for c, d in combinations(common, 2))
    return dict(G)


def seed():
    X, Y = "bczhix", "yjkplm"
    F = set()
    for (b, c), (y, j) in zip(consecutive(X), consecutive(Y)):
        F.update([triangle("a", b, c), triangle(b, y, c),
                  triangle(c, y, j), triangle("t", y, j)])
    return F


def frame(tag, i):
    return [*ARMS[tag], *[tag + str(i) + v for v in 'RML']]


def cap(tag):
    local = dict(zip("uvSMT", frame(tag, 3)))
    local.update({v: tag + v for v in "wrRldgLf"})
    C = {word: triangle(*(local[v] for v in word)) for word in CAP["14"][0].split()[1:-1]}
    assert len(C) == len(set(C.values())) == 19
    links = dual(C.values())
    dist = distances(links, C["uvw"])
    assert max(dist.values()) == 5
    assert [dist[C[v]] for v in ("uvw", "RSv", "MRS", "LMT", "LTu")] == [0, 3, 4, 4, 3]
    return C


def cap_marks(frame, triangles, state):
    marks = selected_ports(frame, state)
    graph = defaultdict(set)
    seen = set()
    for word in CAP[state]:
        path = word.split()
        for x, y in zip(path, path[1:]):
            graph[x].add(y)
            graph[y].add(x)
            if x.isdigit() or y.isdigit():
                i, t = (x, y) if x.isdigit() else (y, x)
                assert ports(frame)[int(i)] <= triangles[t]
            else:
                common = triangles[x] & triangles[y]
                assert len(common) == 2
                marks.add(common)
        assert seen.isdisjoint(path) and len(path) == len(set(path))
        seen.update(path)
    assert seen == set(triangles) | set(state)
    trace(graph, state)
    return marks


def strip(outer, inner):
    a, b, R, M, L = outer
    u, v, r, m, l = inner
    assert (a, b) == (u, v)
    return [triangle(*row) for row in
            ((b, R, r), (R, M, r), (M, r, m), (M, m, l), (M, L, l), (a, L, l))]


def schedule(h, tag, full, odd):
    if tag == "Z" and odd:
        return ["14"] + ["1423"]*(h-3)
    if not full or tag == "Z":
        if tag == "X":
            return ["14"] + ["1423"]*(h-5-odd) + ["12", "24"] + ["1234"]*odd
        return ["1234"]*(h-4) + ["23", "14"]
    if tag == "X":
        k = h-5-odd
        return [["0234", "0312"][(k-1-i) % 2] for i in range(k)] + ["0134", "0123", "0124"] + ["0234"]*odd
    k = h-5
    return [["0312", "0234"][(k-1-i) % 2] for i in range(k)] + ["0412", "0423", "01"]


def patch(h, tag, visits, odd):
    rings = [frame(tag, i) for i in range(3, h+1)]
    base = cap(tag)
    strips = [strip(rings[i+1], rings[i]) for i in range(h-3)]
    faces = set(base.values()).union(*strips)
    assert len(faces) == 19 + 6*(h-3)
    for i, row in enumerate(strips):
        assert all(len(a & b) == 2 for a, b in zip(row, row[1:]))
        assert all(ports(rings[i+1])[j] <= row[k] for j, k in enumerate([0, 1, 4, 5], 1))
        assert all(ports(rings[i])[j] <= row[k] for j, k in enumerate([0, 2, 3, 5], 1))

    def assemble(full):
        route = schedule(h, tag, full, odd)
        assert len(route) == len(rings)
        marks = cap_marks(rings[0], base, route[0])
        for i, (inner, outer) in enumerate(zip(route, route[1:])):
            row = strips[i]
            marks |= selected_ports(rings[i+1], outer)
            for bit, a, b in zip(TRANSFER[inner, outer], row, row[1:]):
                if bit == "1":
                    marks.add(a & b)
        graph = {t: set() for t in faces}
        for e in marks:
            cells = I[e]
            if len(cells) == 2:
                a, b = cells
                graph[a].add(b)
                graph[b].add(a)
            else:
                a, = cells
                i = str(ports(rings[-1]).index(e))
                graph[a].add(i)
                graph[i] = {a}
        trace(graph, route[-1])
        return marks

    I = incidence(faces)
    assert {e for e, fg in I.items() if len(fg) == 1} == set(ports(rings[-1]))
    return faces, assemble(False) if visits else set(), assemble(True) if visits else set(), strips


def check_order(faces, marks, full, contacts, apex):
    I = incidence(faces)
    assert marks <= set(I)
    graph = {t: set() for t in faces if full or t != GAP}
    for e in marks:
        f, g = I[e]
        graph[f].add(g)
        graph[g].add(f)
    assert all(len(nn) == 2 for nn in graph.values())
    assert connected(graph, next(iter(graph))) == set(graph)
    disk = {f for f in graph if apex not in f}
    G = {t: graph[t] & disk for t in disk}
    assert connected(G, next(iter(G))) == disk
    ends = {f & g for f in disk for g in graph[f] if g not in disk}
    assert ends == contacts
    assert sorted(map(len, G.values())) == [1, 1] + [2] * (len(disk) - 2)
    return G


def rim(h):
    return [x for tag in ARMS for x in reversed(frame(tag, h)[2:])]


def check_face_degree(F, G, h, odd):
    around = {v: G[v]-GAP for v in GAP}
    ring = set.union(*around.values())
    outer = set(G) - GAP - ring
    assert len(ring) == 6*h+3-3*odd and len(outer) == 3*h+4-odd
    I = incidence(F)
    reaches = {v: set() for v in outer}
    for s in GAP:
        path = around[s]
        count = 0
        for x, y in combinations(sorted(path), 2):
            if y not in G[x]:
                continue
            others = set().union(*I[edge(x, y)]) - {s, x, y}
            z, = others
            assert z in outer and s not in reaches[z]
            reaches[z].add(s)
            count += 1
        assert count == 2*h+1-odd
    assert [sum(len(roles) == j for roles in reaches.values()) for j in range(4)] == [0, 6, 3*h-3, 1-odd]
    assert all(9*len(G[x]) == 2*len(G)+16-odd for x in GAP)


def rename(block, labels):
    return {frozenset(labels.get(v, v) for v in f) for f in block}


def split(F, old, new, site, first, last, through, label):
    """Keep the child on the side through the given neighbor under its old name."""
    ring = defaultdict(set)
    for t in F:
        if site in t:
            u, v = t - {site}
            ring[u].add(v)
            ring[v].add(u)
    assert label not in set().union(*F) and first in ring and last in ring
    parts = {}
    for v in ring:
        if v not in (first, last):
            parts[v] = {v}
            frontier = [v]
            for j in frontier:
                for w in ring[j] - {first, last} - parts[v]:
                    parts[v].add(w)
                    frontier.append(w)
    left = parts[through]
    right = ring.keys()-left-{first,last}
    assert len(left) >= 2 and len(right) >= 2 and all(parts[w] == right for w in right)
    for marks in (old, new):
        if marks:
            assert edge(site, first) in marks and edge(site, last) in marks
    for block in (F, old, new):
        for f in list(block):
            if site in f and f & right:
                assert f.isdisjoint(left)
                block.remove(f)
                block.add(f-{site}|{label})
    for endpoint in (first, last):
        F.add(triangle(site, label, endpoint))
        for marks in (old, new):
            if marks:
                marks.add(edge(label, endpoint))


def assemble(h, odd):
    R = rim(h)
    if odd:
        M = R[1::3]
        F = {GAP, triangle(*M)}
        for i, (x, y) in enumerate(consecutive(M)):
            F.add(triangle(x, y, R[3*i+2]))
        common = {edge(M[1], M[0]), edge(M[1], M[2])}
        labels = {frame(x,h)[2]:frame(y,h)[4] for x,y in consecutive("XYZ")}
    else:
        F = {GAP} | {triangle("O", u, v) for u, v in consecutive(R)}
        F.update(triangle(ARMS[x][1], frame(x,h)[2],frame(y,h)[4])
                 for x,y in consecutive("XYZ"))
        common = {edge(R[1], R[2]), edge(R[2], R[3])}
        common |= {edge("O", r) for r in R if r != R[2]}
        labels = {}
    visits = h >= 6+odd
    old = common.copy() if visits else set()
    new = old.copy()
    for tag in ARMS:
        faces, short, long, _ = patch(h, tag, visits, odd)
        F |= faces
        old |= short
        new |= long
    F, old, new = [rename(S, labels) for S in (F, old, new)]
    G = check_sphere(F)
    check_face_degree(F, G, h, odd)
    return F, old, new


def padding(h, odd):
    R = rim(h)
    if odd:
        right = frame("Y", h-1)[2] if h > 3 else "YR"
        return [(R[1], R[3], R[0], R[4], "U"),
                (R[7], R[0], R[6], R[1], "V"),
                (R[4], right, R[1], R[3], "W")]
    return [("O", R[0], R[4], R[1], "B"),
            ("O", R[0], R[3], R[1], "C"),
            ("B", R[4], R[7], R[5], "D"),
            ("D", R[8], R[4], R[0], "E")]


def build(h, odd=False, extra=0):
    assert h >= 3 and 0 <= extra <= 4-odd
    L = h+2-odd
    F, old, new = assemble(h, odd)
    for step in padding(h, odd)[:extra]:
        split(F, old, new, *step)
    F, old, new = [rename(S, {"Zd": "p"}) for S in (F, old, new)]
    G = check_sphere(F)
    n = len(G)
    assert n == 9*h+10-4*odd+extra and len(F) == 2*n-4
    degree = 2*h+4-odd
    assert all(len(G[t]) == degree == (2*n+16)//9 for t in GAP)
    assert len(G["p"]) == 5 and G["p"].isdisjoint(GAP)
    disk = {t for t in F if "p" not in t}
    B = dual(disk)
    d = distances(B, GAP)
    girth = min(2 + distances(B, u, GAP)[v] for u, v in combinations(B[GAP], 2))
    assert girth == degree
    assert all(max(d[t] for t in disk if x in t) == L == (n+8)//9 for x in GAP)
    if old:
        u, v = ("Zf", "Zg") if odd else ("Zg", "Zf")
        assert {r for r in G["p"] if edge("p", r) not in old} == {u}
        contacts = {edge(u, "Zr" if odd else "Zl"), edge(u, v)}
        short = check_order(F, old, False, contacts, "p")
        long = check_order(F, new, True, contacts, "p")
        changed = {t for t in short if short[t] != long[t]}
        assert max(d[t] for t in changed) == L < max(d.values())
        assert all(sum(d[t] == j for t in changed) >= 2 for j in range(1, L+odd))
        assert all(d[t] > L for t in disk if "O" in t)
    info = len(changed) if old else "-"
    print(f"h={h}  odd={int(odd)}  splits={extra}  n={n}  degree={degree}  "
          f"disk={len(disk)}  radius={L}  visits changed={info}")
    return F, disk, G


def compare_source(path):
    text = Path(path).read_text(encoding="utf-8")
    data = re.findall(r"\\moveentry\{(\d+)\}\{(\d+)\}\{([01]{5})\}", text)
    assert sorted(data) == sorted((a, b, w) for (a, b), w in TRANSFER.items())
    cap_data = text.split(r"\label{capstates}", 1)[1]
    tab = cap_data.split(r"\toprule", 1)[1].split(r"\bottomrule", 1)[0]
    tab = re.sub(r"\\\\\s*&\s*\\phantom\{.\s*\}", " ", tab)
    actual = {}
    for block in tab.split(r"\addlinespace"):
        rows = [line.split("&") for line in block.split("\\\\") if line.strip()]
        state = rows[0][0].strip()
        assert len(rows) in (1, 2) and state not in actual
        assert all(not label.strip() for label, _ in rows[1:])
        actual[state] = tuple(" ".join(row.split()) for _, row in rows)
    assert CAP == actual
    words = text.split(r"\label{cap}", 1)[1].split(r"\end{array}", 1)[0]
    raw = re.findall(r"\\texttt\{([^}]+)\}", words)
    assert sorted(" ".join(raw).split()) == sorted(cap("X"))
    print("Source matches all seven cap paths and 17 transfers.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("h", type=int, nargs="*", default=[3, 4, 5, 6, 7, 8, 12, 20])
    parser.add_argument("--tex", type=Path)
    args = parser.parse_args()
    verify_transfers()
    if args.tex:
        compare_source(args.tex)
    for h in args.h:
        for odd in (True, False):
            for extra in range(5-odd):
                build(h, odd, extra)
