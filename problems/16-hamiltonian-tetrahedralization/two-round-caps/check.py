"""Finite checks for Two rounds of flips on capped three-polytopes.

Python 3.10+, standard library, no external data.
J is the dual of the first record of McKay's nonham38m4.pc with a face
removed and sites renumbered as in "Joining contours by color changes".
https://users.cecs.anu.edu.au/~bdm/data/planegraphs.html
CC BY 4.0  https://creativecommons.org/licenses/by/4.0/
"""

from collections import Counter, defaultdict
from itertools import combinations, product

if not __debug__:
    raise RuntimeError("Please run without -O")


def simplex(vertices):
    return tuple(sorted(vertices))


def common(a, b):
    return simplex(set(a) & set(b))


def pairs(walk, close=False):
    return zip(walk, walk[1:] + (walk[:1] if close else []))


def incidence(faces):
    rows = defaultdict(list)
    for i, t in enumerate(faces):
        for edge in combinations(t, 2):
            rows[edge].append(i)
    return rows


def dual(faces):
    result = [set() for _ in faces]
    for row in incidence(faces).values():
        assert len(row) in (1, 2)
        if len(row) == 2:
            i, j = row
            result[i].add(j)
            result[j].add(i)
    return result


def sphere(faces):
    assert len(set(faces)) == len(faces)
    assert all(len(set(t)) == 3 and simplex(t) == t for t in faces)
    links = defaultdict(lambda: defaultdict(set))
    for t in faces:
        for v in t:
            a, b = set(t) - {v}
            links[v][a].add(b)
            links[v][b].add(a)
    assert len(faces) == 2 * len(links) - 4
    for link in links.values():
        assert all(len(row) == 2 for row in link.values())
        unseen = set(link)
        stack = [unseen.pop()]
        while stack:
            for u in link[stack.pop()]:
                if u in unseen:
                    unseen.remove(u)
                    stack.append(u)
        assert not unseen
    g = dual(faces)
    assert all(len(row) == 3 for row in g)
    unseen = set(range(len(faces)))
    stack = [unseen.pop()]
    while stack:
        for u in g[stack.pop()]:
            if u in unseen:
                unseen.remove(u)
                stack.append(u)
    assert not unseen
    return g


def order(g, walk, vertices, ends=None, closed=False):
    assert len(set(walk)) == len(walk)
    assert set(walk) == set(vertices)
    if ends is not None:
        assert {walk[0], walk[-1]} == set(ends)
    assert all(b in g[a] for a, b in pairs(walk, closed))


def cap():
    """Lexicographically ordered triangles of the 42-triangle sphere."""
    return [
        (0, 1, 2), (0, 1, 3), (0, 2, 4), (0, 3, 5), (0, 4, 5), (1, 2, 6),
        (1, 3, 7), (1, 6, 7), (2, 4, 8), (2, 6, 9), (2, 8, 9), (3, 5, 10),
        (3, 7, 11), (3, 10, 11), (4, 5, 12), (4, 8, 12), (5, 10, 13),
        (5, 12, 13), (6, 7, 14), (6, 9, 14), (7, 11, 15), (7, 14, 15),
        (8, 9, 16), (8, 12, 17), (8, 16, 17), (9, 14, 18), (9, 16, 18),
        (10, 11, 19), (10, 13, 19), (11, 15, 20), (11, 19, 20), (12, 13, 17),
        (13, 17, 21), (13, 19, 21), (14, 15, 18), (15, 18, 22), (15, 20, 22),
        (16, 17, 21), (16, 18, 22), (16, 21, 22), (19, 20, 21), (20, 21, 22)]


def find_path(g, left, start, end):
    """Return the first spanning path between these ends, or None."""
    if start == end:
        return [start] if len(left) == 1 else None
    interior = left - {start, end}
    if any(len(g[i] & left) < 2 for i in interior):
        return None
    forced = [i for i in g[start] & interior if len(g[i] & left) == 2]
    if len(forced) > 1:
        return None
    for i in forced or sorted(g[start] & left):
        tail = find_path(g, left - {start}, i, end)
        if tail is not None:
            return [start] + tail
    return None


def find_cycle(g, left):
    """Removing one fixed site converts a cycle search to a path search."""
    v = min(left, key=lambda i: (len(g[i] & left), i))
    for a, b in combinations(sorted(g[v] & left), 2):
        path = find_path(g, left - {v}, a, b)
        if path is not None:
            return [v] + path
    raise AssertionError(("no cycle", left))


def cap_routes():
    t = cap()
    g = sphere(t)
    left = set(range(1, len(t)))
    ports = g[0]
    ordinary, host, closed, pendant, apex = {}, {}, {}, {}, {}
    for x in sorted(ports):
        a, b = sorted(ports - {x})
        ordinary[x] = find_path(g, left, a, b)
        host[x] = find_path(g, left - {x}, a, b)
    for size in range(4):
        for omit in combinations(sorted(ports), size):
            closed[omit] = find_cycle(g, left - set(omit))
    for v in t[0]:
        pendant[v] = find_cycle(g, {i for i in left if v not in t[i]})
    for v in range(3, 23):
        surviving = {i for i in left if v not in t[i]}
        apex[v] = {}
        for pair in combinations(sorted(ports & surviving), 2):
            path = find_path(g, surviving, *pair)
            if path is not None:
                apex[v][pair] = path
    return ordinary, host, closed, pendant, apex


A, H, CLOSED, PENDANT, APEX = cap_routes()
B = CLOSED[()]


def cap_checks(show=False):
    t = cap()
    g = sphere(t)
    left = set(range(1, 42))
    assert g[0] == {1, 2, 5}
    assert [g[x] - {0} for x in (1, 2, 5)] == [{3, 6}, {4, 8}, {7, 9}]
    assert [next(iter(set(t[x]) - set(t[0]))) for x in (1, 2, 5)] == [3, 4, 6]
    assert set(A) == set(H) == g[0]
    for x in sorted(g[0]):
        order(g, A[x], left, g[0] - {x})
        order(g, H[x], left - {x}, g[0] - {x})
        assert all(u in H[x][1:-1] for u in g[x] - {0})
    assert len(CLOSED) == 8
    for omit, cycle in CLOSED.items():
        order(g, cycle, left - set(omit), closed=True)
        for x in omit:
            assert g[x] - {0} <= set(cycle)
    for v in t[0]:
        order(g, PENDANT[v], {i for i in left if v not in t[i]}, closed=True)
        x, = [p for p in g[0] if v not in t[p]]
        assert x in PENDANT[v]
    counts = Counter()
    for v in range(3, 23):
        assert APEX[v]
        for pair, walk in APEX[v].items():
            order(g, walk, {i for i in left if v not in t[i]}, pair)
            assert set(pair) <= g[0]
            counts[pair] += 1
    assert counts == {(1, 2): 11, (1, 5): 13, (2, 5): 9}
    degrees = Counter(v for face in t for v in face)
    assert set(degrees.values()) == {5, 6}
    assert [degrees[v] for v in t[0]] == [5, 5, 6]
    assert not set(t[3]) & set(t[25])
    print("42 triangles, all 3 ordinary, 3 host, 8 closed, 3 pendant requests verified")
    print("20 private apices, available pairs", dict(sorted(counts.items())))
    if show:
        for name, rows in (("ordinary", A), ("host", H), ("closed", CLOSED),
                           ("pendant", PENDANT), ("apex", APEX)):
            for key, row in rows.items():
                print(name, key, row)


# The 37 triangles of the attachment. Add the opening at index 37.
J = [
    (0, 1, 3), (0, 2, 5), (0, 3, 6), (0, 5, 6), (1, 2, 4),
    (1, 3, 7), (1, 4, 7), (2, 4, 5), (3, 6, 8), (3, 7, 8),
    (4, 5, 9), (4, 7, 8), (4, 8, 10), (4, 9, 11), (4, 10, 11),
    (5, 6, 9), (6, 8, 9), (8, 9, 12), (8, 10, 12), (9, 11, 13),
    (9, 12, 13), (10, 11, 13), (10, 12, 14), (10, 13, 17), (10, 14, 17),
    (12, 13, 15), (12, 14, 16), (12, 15, 19), (12, 16, 19), (13, 15, 18),
    (13, 17, 18), (14, 16, 20), (14, 17, 20), (15, 18, 19), (16, 19, 20),
    (17, 18, 20), (18, 19, 20)]
THROUGH = [0, 2, 3, 15, 10, 13, 19, 20, 25, 27, 28, 34, 31, 26, 22, 24, 32,
           35, 36, 33, 29, 30, 23, 21, 14, 12, 18, 17, 16, 8, 9, 11, 6, 4, 7, 1]
END = [1, 3, 2, 0, 5, 6, 4, 7, 10, 15, 16, 8, 9, 11, 12, 14, 13, 19, 21,
       23, 24, 22, 18, 17, 20, 25, 27, 28, 26, 31, 32, 35, 30, 29, 33, 36, 34]


def matching_counts(g):
    """Count components in every complement of a perfect matching."""
    mate = {}
    counts = Counter()

    def visit(left):
        if left:
            a = min(left, key=lambda i: (len(g[i] & left), i))
            for b in sorted(g[a] & left):
                mate[a], mate[b] = b, a
                visit(left - {a, b})
                del mate[a], mate[b]
            return
        unseen = set(range(len(g)))
        components = 0
        while unseen:
            components += 1
            stack = [unseen.pop()]
            while stack:
                v = stack.pop()
                for w in g[v] - {mate[v]}:
                    if w in unseen:
                        unseen.remove(w)
                        stack.append(w)
        counts[components] += 1
    visit(set(range(len(g))))
    return counts


def patch_checks():
    g = sphere(J + [(0, 1, 2)])
    assert g[37] == {0, 1, 4} and g[5] == {0, 6, 9}
    assert [sum(v in f for f in J) - 1 for v in range(3)] == [3, 3, 2]
    order(g, THROUGH, set(range(37)) - {5}, {0, 1})
    order(g, END, range(37))
    assert END[0] == 1
    counts = matching_counts(g)
    assert counts == {2: 100, 3: 209, 4: 104}
    print("38-node dual, matching complements by components", dict(sorted(counts.items())))


def box_chain(h):
    """Successive octahedra with the opposite faces as gluing sites."""
    faces = []
    for j in range(h):
        low = tuple(range(3*j, 3*j + 3))
        high = tuple(v + 3 for v in low)
        more = [simplex(t) for t in product(*zip(low, high))]
        if j:
            faces.remove(low)
            more.remove(low)
        faces += more
    return faces


def cyclic_order(g):
    def extend(path, left):
        if not left:
            if path[0] in g[path[-1]]:
                yield path
            return
        for w in sorted(g[path[-1]] & left):
            yield from extend(path + [w], left - {w})
    return next(extend([0], set(range(1, len(g)))))


def locate(triangles, neighbor):
    return next(i for i, t in enumerate(triangles) if len(common(t, neighbor)) == 2)


def family(h, prescribed=None):
    """Construct the old sphere of the sharp family and every prescribed route."""
    base = box_chain(h)
    g = sphere(base)
    if prescribed is None:
        cycle = cyclic_order(g)
    else:
        cycle = [base.index(tuple(map(int, t))) for t in prescribed]
        order(g, cycle, range(len(base)), closed=True)
    m = len(cycle)
    assert m == 6*h + 2
    fresh = 3*(h+1)
    ring = []
    marked = set()
    for j, node in enumerate(cycle):
        center = fresh
        fresh += 1
        entry, exit_side = [common(base[node], base[cycle[k % m]]) for k in (j-1, j+1)]
        extra, = set(combinations(base[node], 2)) - {entry, exit_side}
        marked.add(len(ring) + (j % 2))
        for e in (entry, extra, exit_side):
            ring.append(simplex((*e, center)))
    intermediate = sphere(ring)
    order(intermediate, list(range(len(ring))), range(len(ring)), closed=True)
    assert all(not (intermediate[s] & marked) for s in marked)
    grouped = []
    for i, t in enumerate(ring):
        if i in marked:
            a, b = [set(common(t, ring[j % len(ring)])) for j in (i-1, i+1)]
            corners = list(a & b) + list(a - b) + list(b - a)
            labels = corners + list(range(fresh, fresh+18))
            fresh += 18
            more = [simplex(labels[v] for v in f) for f in J]
        else:
            more = [simplex((*e, fresh)) for e in combinations(t, 2)]
            fresh += 1
        grouped.append(more)
    old = [t for group in grouped for t in group]
    graph = sphere(old)
    index = {t: i for i, t in enumerate(old)}
    assert len(old) == 43*m
    owners = {}
    for i in marked:
        reach = {index[t] for t in grouped[i]}
        for v in reach | set.union(*(graph[v] for v in reach)):
            assert v not in owners
            owners[v] = i

    def routes(r):
        assert 0 <= r <= m//2
        partial = []
        current = []
        for j in range(m):
            a = 3*j
            if j % 2 and j < 2*r:
                partial.append(current + [a, a+2, a+1])
                current = []
            else:
                current.extend([a, a+1, a+2])
        if partial:
            partial[0] = current + partial[0]
        else:
            partial = [current]
        full = []
        omitted = set()
        for line in partial:
            out = []
            for k, v in enumerate(line):
                if v in marked:
                    if r and k == 0:
                        route = END[::-1]
                    elif r and k == len(line) - 1:
                        route = END
                    else:
                        route = THROUGH
                        omitted.add(index[grouped[v][5]])
                else:
                    i, j = [locate(grouped[v], ring[line[l % len(line)]]) for l in (k-1, k+1)]
                    z, = {0, 1, 2} - {i, j}
                    route = [i, z, j]
                out.extend(index[grouped[v][k]] for k in route)
            full.append(out)
        assert len(full) == max(1, r) and len(omitted) == m-2*r
        flat = sum(full, [])
        assert sorted(flat + list(omitted)) == list(range(len(graph)))
        for path in full:
            assert all(b in graph[a] for a, b in pairs(path, not r))
        assert len(set.union(set(), *(graph[v] for v in omitted))) == 3*len(omitted)
        return full, omitted

    all_routes = [routes(r) for r in range(m//2+1)]
    # An ordinary label in the first outgoing triangle has a fixed turn.
    chosen = index[grouped[2][0]]
    turns = set()
    for rows, omitted in all_routes:
        row, = [line for line in rows if chosen in line]
        i = row.index(chosen)
        assert i > 0 and i+1 < len(row)
        turns.add(simplex([row[i-1], row[i+1]]))
    assert len(turns) == 1
    print(f"h={h}, {len(old)} old triangles, all {m//2+1} route systems verified")
    return old, chosen, all_routes


def insertion(t, labels):
    return simplex(labels[v] for v in t)


def cap_family(old, focus=None):
    """Insert 41 triangles per label and check the new sphere combinatorially."""
    fresh = max(max(t) for t in old) + 1
    local = cap()
    result = []
    for t in old:
        rim = t if focus is None else sorted(t, key=lambda v: v == focus)
        labels = dict(zip(local[0], rim))
        if focus in t:
            assert labels[2] == focus
        for v in range(3, 23):
            labels[v] = fresh
            fresh += 1
        result.extend(insertion(face, labels) for face in local[1:])
    sphere(result)
    degrees = Counter(v for t in result for v in t)
    assert min(degrees.values()) == 5 and max(degrees.values()) <= 165
    if focus is not None:
        assert sum(focus in t for t in old) == 33
        assert degrees[focus] == 165
    assert 2*fresh == 41*len(old) + 4
    print(f"{fresh} sites, {len(result)} triangles, degrees 5 to {max(degrees.values())}")


def paper_checks():
    """Compare the triangle lists and long orders to the distributed source."""
    from pathlib import Path
    import re
    source = Path(__file__).resolve().parent.parent / "two-round-caps.tex"
    s = source.read_text(encoding="utf8")
    for key, expected in (("tab:forty", cap()), ("tab:J", J+[(0, 1, 2)])):
        table = s.split(r"\label{" + key + "}", 1)[1].split(r"\end{table}", 1)[0]
        data = table.split(r"\midrule", 1)[1].split(r"\bottomrule", 1)[0]
        entries = re.findall(r"(\d+)&(\d+),(\d+),(\d+)", data)
        assert len(entries) == len(expected)
        found = {int(i): (int(a), int(b), int(c)) for i, a, b, c in entries}
        assert found == dict(enumerate(expected))
    for key, expected in (("terminal", END), ("through", THROUGH)):
        body = s.split(r"\label{" + key + "}", 1)[1].split(r"\end{equation}", 1)[0]
        assert list(map(int, re.findall(r"\d+", body))) == expected
    print("manuscript tables and both long orders agree")


if __name__ == "__main__":
    import sys
    if "--paper" in sys.argv:
        paper_checks()
    cap_checks("--show" in sys.argv)
    patch_checks()
    for length in (1, 2, 3):
        cap_family(family(length)[0])
    example = "015 045 456 567 678 468 348 378 357 135 123 234 024 012"
    cap_family(family(2, example.split())[0], focus=4)
