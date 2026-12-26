"""Construct optimally retained paths and cycles for the block family.

A row (a,b) records the two used faces of one tetrahedron. Ports in
adjacent rows have identical labels. Virtual links join two ports only
during the construction of a branch. All certificates are plain cell lists.
"""
from itertools import combinations
from pathlib import Path
import json

p = "p"
block = "dxcab12345"


def sites(i):
    return [s + str(i) for s in block]


def face(*args):
    return frozenset(args)


def edges(poly):
    return [face(a, b) for a, b in zip(poly, poly[1:] + poly[:1])]


def positions(word):
    result = {p: [0, 0, 1, 1]}
    for i, j in enumerate(word):
        l = 6*i
        scheme = [(8, -8, 0), (0, 0, 0), (-8, -8, 0), (4, j, 1), (-4, j, 1),
                  (6, 0, 4), (3, 7, 4), (0, 10, 4), (-3, 7, 4), (-6, 0, 4)]
        for v, (x, y, h) in zip(sites(i), scheme):
            result[v] = [x + 8*l, y - 2*l*x - 8*l*l, h, h + 1]
    return result


def ring(i):
    labels = dict(zip(block, sites(i)))
    return [face(p, *(labels[s] for s in t)) for t in
            ("xab", "xda", "da1", "a12", "a23", "ab3", "b34", "b45", "bc5", "xbc")]


def run(rows, cells, start, end):
    """Route an interval, possibly with one or both ends at a free port."""
    links = [start] + [a & b for a, b in zip(cells, cells[1:])] + [end]
    for t, a, b in zip(cells, links, links[1:]):
        assert len(a) == len(b) == 3 and a | b == t and a != b
        rows.append((a, b))


def chain(poly, e, f):
    """Triangulate from side e to side f in path order."""
    assert e != f
    a = edges(poly).index(e)
    poly = poly[a:] + poly[:a]
    result = []
    while len(poly) > 3:
        if face(*poly[1:3]) != f:
            result.append(face(*poly[:3]))
            poly.pop(1)
        else:
            result.append(face(poly[-1], *poly[:2]))
            poly = [poly[-1]] + poly[1:-1]
    assert f in edges(poly)
    return result + [face(*poly)]


def pocket(rows, apex, poly, e, f):
    run(rows, [t | {apex} for t in chain(poly, e, f)], e | {apex}, f | {apex})


def trace(rows, start):
    result, prev, at = [], None, start
    while True:
        choices = [b if a == at else a for a, b in rows if at in (a, b) and prev not in (a, b)]
        if not choices:
            return result, at
        nxt = choices[0]
        result.append(at | nxt)
        if nxt == start:
            return result, nxt
        prev, at = at, nxt
        assert len(result) <= len(rows)


def close(rows, q, poly, extra):
    """Choose the lower triangulation after computing the upper pairing."""
    while True:
        links = rows + extra
        exposed = {t for edge in links for t in edge if sum(t in e for e in links) == 1}
        marks = [s for s in edges(poly) if s | {q} in exposed]
        assert len(marks) == len(exposed) and marks and len(marks) % 2 == 0
        if len(marks) == 2:
            pocket(rows, q, poly, *marks)
            return
        for e, f in zip(marks, marks[1:]):
            if trace(links, e | {q})[1] != f | {q}:
                a, b = edges(poly).index(e), edges(poly).index(f)
                poly = poly[a:] + poly[:a]
                pocket(rows, q, poly[:b-a+2], e, f)
                poly = poly[:1] + poly[b-a+1:]
                break
        else:
            raise AssertionError("no two successive contacts on distinct paths")


def gap(rows, q, poly, marks, both):
    """Visit a gap from the left, optionally using its right incidence."""
    a, b = poly[0], poly[-1]
    first = face(p, q, a)
    last = face(p, q, b)
    touched = [j for j, s in enumerate(edges(poly)[:-1]) if s in marks]
    if not touched:
        run(rows, [s | {p, q} for s in edges(poly)[:-1]], first,
            last if both else face(q, poly[-2], b))
        return poly
    # In a branch, the only two marks are the consecutive path sides.
    i, j = touched
    assert i + 1 == j
    stop = len(poly)-1-int(both)
    assert j < stop
    for u, v, w in [(0, i, j), (j, j, stop)]:
        if w > u+1:
            pocket(rows, p, poly[u:w+1], face(poly[u], poly[w]), face(*poly[v:v+2]))
    c, d = poly[j], poly[stop]
    rows += [(first, face(p, a, c)), (face(p, c, d), face(q, c, d))]
    if both:
        rows.append((face(q, d, b), last))
    return [a, c, d] + ([b] if both else [])


def assemble(C, tips, word, turns=()):
    """Close once around a branch, then forget the virtual return."""
    qid = min(tips, key=lambda i: (word[i], i))
    d0, x0, c0, a0, q = sites(qid)[:5]
    aligned = word[qid] == 4
    a = C.index(x0)
    C = C[a:] + C[:a]
    assert C[1] == c0 and C[-1] == d0
    rows, lower = [], [x0, c0]
    which = {sites(i)[1]: i for i in tips}
    pos = [j for j, z in enumerate(C) if z in which]
    for n, j in enumerate(pos):
        i = which[C[j]]
        d, x, c, a, b = sites(i)[:5]
        cells = ring(i)[:-1]
        start = face(p, b, x)
        if i == qid and aligned:
            cells[:2] = [face(x, a, b, d), face(p, a, b, d)]
            start = face(x, b, d)
        run(rows, cells, start, face(p, b, c))
        if i != qid:
            # The copy of B under the row and its two upper cells.
            rows += [(face(q, x, c), face(q, b, x)),
                     (face(q, b, x), face(p, b, x)),
                     (face(p, b, c), face(p, q, c))]
            lower.append(c)
        end = n + 1 == len(pos)
        free = C[j+1:] + ([] if aligned else [x0]) if end else C[j+1:pos[n+1]+1]
        lower += gap(rows, q, free, turns, end and not aligned)[1:]
    if not aligned:
        assert lower.pop() == x0
    extra = [tuple(s | {p} for s in turns)] if turns else []
    close(rows, q, lower, extra)
    if turns:
        begin, finish = extra[0]
    else:
        begin = finish = rows[0][0]
    path, exit_port = trace(rows, begin)
    assert len(path) == len(rows) and finish == exit_port
    return path


def balanced(poly):
    """A dissection with branching in the triangle tree."""
    if len(poly) < 3:
        return []
    j = len(poly)//2
    return ([face(poly[0], poly[j], poly[-1])] +
            balanced(poly[:j+1]) + balanced(poly[j:]))


def diam(H, index):
    # Nodes are triples or distinguished sides of H.
    nodes = H + list(index)
    adj = {a: [b for b in nodes if a != b and len(a & b) == 2] for a in nodes}
    assert sum(map(len, adj.values())) == 2*(len(nodes)-1)
    assert all(len(adj[t]) > 1 for t in H)

    def descendants(t, prev):
        return [t] + [x for u in adj[t] if u != prev for x in descendants(u, t)]

    def to(t, v, prev=None):
        if t == v:
            return [v]
        u = next(u for u in adj[t] if u != prev and v in descendants(u, t))
        return [t] + to(u, v, t)

    def weight(path):
        return sum(2 if t in index else int(len(adj[t]) == 2) for t in path)

    path = max((to(u, v) for u, v in combinations(index, 2)), key=weight)
    return path, weight(path), adj, descendants


def optimal(H, C, index, word):
    path, value, adj, descendants = diam(H, index)
    result = []
    for n, t in enumerate(path):
        if t in index:
            i = index[t]
            cap = [face(p, *sites(i)[:3])] + ring(i)[1:] + ring(i)[:1]
            result += cap if n else list(reversed(cap))
        elif len(adj[t]) == 2:
            result.append(t | {p})
        else:
            left, right = path[n-1], path[n+1]
            child, = set(adj[t]) - {left, right}
            region = descendants(child, t)
            tips = {index[v] for v in region if v in index}
            members = t.union(*region, *(sites(j)[:3] for j in tips))
            subpoly = [u for u in C if u in members]
            result += assemble(subpoly, tips, word, (t & left, t & right))
    return result, value


def example(word, choice):
    word = list(map(int, word))
    k = len(word)
    indices = list(reversed(range(k)))
    C = [v for i in indices for v in sites(i)[:3]]
    poly = [v for i in indices for v in sites(i)[:3:2]]
    leaf = {face(*sites(i)[:3:2]): i for i in indices}
    H = (chain(poly, *list(leaf)[:2]) if choice == "chain" else balanced(poly))
    old = [t | {p} for t in H]
    for i in indices:
        old += [face(p, *sites(i)[:3])] + ring(i)
    cycle = assemble(C, indices, word)
    data = {"word": word, "layout": choice, "vertices": positions(word),
            "old": list(map(sorted, old)), "cycle": list(map(sorted, cycle))}
    if set(word) == {3}:
        route, value = optimal(H, C, leaf, word)
        assert len(set(old) - set(route)) == 4*k-2-value
        assert len(set(old) - set(cycle)) == 4*k-2
        data.update(weight=value, path=list(map(sorted, route)))
    return data


CASES = [("333", "chain"), ("33333", "balanced"), ("3"*8, "balanced"),
         ("3"*11, "chain"), ("4"*6, "balanced"), ("4434344", "chain")]


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("enable Python assertions")
    for text, kind in CASES:
        obj = example(text, kind)
        print(text, kind, len(obj["cycle"]), len(obj.get("path", [])), obj.get("weight"))
        name = f"{kind}-{text}.json"
        Path(__file__).with_name(name).write_text(json.dumps(obj, indent=1) + "\n")
