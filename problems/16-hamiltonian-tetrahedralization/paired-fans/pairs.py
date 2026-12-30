"""Construct a traversal of a convex bipyramid or boundary fan with exterior paths.

Python 3.10+. Rim sites are 0,...,m-1. Poles are -1 and -2. A port
number 2*i+r denotes the triangle over side i at pole -1-r. Each
pair in the input is a separate exterior path. In the returned order
an integer is its index and a frozenset is a tetrahedron. The actual
direction of an exterior path follows from its neighboring tetrahedra.
"""

from collections import Counter
from itertools import permutations

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

# Diagnostic counts do not affect the choice of a path.
steps = Counter()


def cell(row, a, b, c):
    return frozenset((-1 - row, a, b, c))


def bridge(u, v):
    return frozenset((-1, -2, u, v))


def face(order, port):
    i, row = divmod(port, 2)
    j = order.index(i)
    return frozenset((-1 - row, i, order[(j + 1) % len(order)]))


def rotate(order, k):
    k %= len(order)
    return order[k:] + order[:k]


def ports(order, pairs):
    result = {}
    for i, (x, y) in enumerate(pairs):
        assert x != y and x not in result and y not in result
        result[x] = result[y] = i
    labels = [{r for r in (0, 1) if 2*v+r in result} for v in order]
    assert sum(map(len, labels)) == 2*len(pairs)
    return result, labels


def alternating(order, pairs):
    """One exterior path at every corner, alternating between poles."""
    if len(order) != len(pairs):
        return False
    marked = {frozenset(pair) for pair in pairs}
    for v, w in zip(order[-1:]+order[:-1], order):
        if not any(frozenset((2*v+r, 2*w+r)) in marked for r in (0, 1)):
            return False
    return True


def fan(order):
    return [[cell(r, order[0], order[j], order[j+1])
             for j in range(1, len(order)-1)] for r in (0, 1)]


def owners(order, cells, pairs):
    by_face = {}
    for t in cells:
        for v in t:
            f = t - {v}
            if -1 in f or -2 in f:
                by_face[f] = t
    return [(by_face[face(order, i)], by_face[face(order, j)]) for i, j in pairs]


def path_in_triangle(order, pairs):
    steps["triangle"] += 1
    cells = [cell(r, *order) for r in (0, 1)]
    adjacent = {c: {cells[1-r]} for r, c in enumerate(cells)}
    for i, ends in enumerate(owners(order, cells, pairs)):
        adjacent[i] = set(ends)
        for c in ends:
            adjacent[c].add(i)
    for word in permutations(adjacent):
        if all(v in adjacent[u] for u, v in zip(word, word[1:])):
            return list(word)
    raise AssertionError("missing triangular route")


def vertical(order, location):
    steps["vertical"] += 1
    ladder = fan(order)
    word = [location[2*order[0]]]
    for i, v in enumerate(order[1:-1]):
        r = i % 2
        word.extend((ladder[r][i], location[2*v], ladder[1-r][i]))
    return word + [location[2*order[-1]]]


def axial(order, pairs):
    steps["axial"] += 1
    word = []
    matching = {frozenset(p): i for i, p in enumerate(pairs)}
    for i, v in enumerate(order):
        w = order[(i+1) % len(order)]
        word.append(bridge(v, w))
        paths = [matching[p] for r in (0, 1)
                 if (p := frozenset((2*v+r, 2*w+r))) in matching]
        assert len(paths) == 1
        word.append(paths[0])
    return word

def horizontal(order, pairs):
    """The two exceptional predecessors of an alternating matching."""
    ladder = fan(order)
    ends = owners(order, ladder[0] + ladder[1], pairs)
    next_row = []
    for r in (0, 1):
        row = ladder[r]
        link, closing, repeat = {}, [], []
        for i, (a, b) in enumerate(ends):
            if a not in row:
                assert b not in row
                continue
            x, y = sorted((row.index(a), row.index(b)))
            if x == y:
                assert x == len(row)-1
                repeat.append(i)
            elif x+1 == y and x not in link:
                link[x] = i
            else:
                assert (x, y) == (0, len(row)-1)
                closing.append(i)
        assert len(repeat) + len(closing) <= 1
        seq = [row[0]]
        for i, t in enumerate(row[1:]):
            if i in link:
                seq.append(link[i])
            seq.append(t)
        # Both rows can end at the first column.
        next_row.append((repeat or closing) + seq[::-1])
    return next_row[0] + next_row[1][::-1]


def order_graph(edges):
    """Return the order of a connected path. Parallel edges count twice."""
    ends = [u for u in edges if len(edges[u]) == 1]
    assert len(ends) == 2
    order, prev, u = [], None, ends[0]
    while True:
        order.append(u)
        following = [v for v in edges[u] if v != prev]
        if not following:
            break
        (v,) = following
        prev, u = u, v
    assert len(order) == len(edges) and order[-1] == ends[1]
    return order


def add_edge(edges, x, y):
    assert x != y
    edges[x].append(y)
    edges[y].append(x)


def delete_edge(edges, x, y):
    edges[x].remove(y)
    edges[y].remove(x)


def components(edges):
    comp = {}
    for start in edges:
        if start in comp:
            continue
        comp[start] = start
        todo = [start]
        for u in todo:
            for v in edges[u]:
                if v not in comp:
                    comp[v] = start
                    todo.append(v)
    return comp


def ladder_path(order, pairs):
    """Place the fan center between two singly marked sides."""
    steps["ladder"] += 1
    loc, lab = ports(order, pairs)
    (a,) = lab[0]
    b = 1-a
    assert lab[-1] == {a}
    m = len(order)
    last = m-2
    # Gap i lies between positions i and i+1. A locked row
    # must use its exterior path as its step in that gap.
    lock, row = [], []
    for i in range(m-1):
        if len(lab[i] | lab[i+1]) == 1:
            lock.append(None)
            row.append(1-next(iter(lab[i])))
        else:
            (r,) = (r for r in lab[i] & lab[i+1]
                    if loc[2*order[i]+r] == loc[2*order[i+1]+r])
            lock.append(r)
            row.append(r)
    free = [lock[i] is None and (i == 0 or lock[i-1] is None)
            for i in range(m-1)]
    free.append(lock[-1] is None)
    assert sum(free) % 2 == 0
    double = [sum(free[:i+1]) % 2 for i in range(m-1)]
    rails = fan(order)

    def t(i, r):
        return rails[r][i-1]

    def rung(i):
        return t(i, a), t(i, b)

    edges = {u: [] for u in rails[0] + rails[1]}
    for i, ends in enumerate(owners(order, list(edges), pairs)):
        edges[i] = []
        for u in ends:
            add_edge(edges, i, u)

    for i in range(1, last):
        for r in (0, 1):
            if (double[i] or row[i] == r) and lock[i] != r:
                add_edge(edges, t(i, r), t(i+1, r))
    for i in range(2, last):
        if not double[i-1] and not double[i]:
            add_edge(edges, *rung(i))
    for i, outer in ((1, 0), (last, m-1)):
        if not free[outer]:
            delete_edge(edges, t(i, a), loc[2*order[outer]+a])
            add_edge(edges, *rung(i))
    assert all(len(v) in (1, 2) for v in edges.values())
    assert sum(len(v) == 1 for v in edges.values()) == 2

    # Join components across unused rungs, one double interval at a time.
    while True:
        comp = components(edges)
        if len(set(comp.values())) == 1:
            return order_graph(edges)
        for i in range(1, last):
            x, y = rung(i)
            u, v = rung(i+1)
            if comp[x] != comp[y] and u in edges[x] and v in edges[y]:
                delete_edge(edges, x, u)
                delete_edge(edges, y, v)
                add_edge(edges, x, y)
                add_edge(edges, u, v)
                steps["rail switch"] += 1
                break
        else:
            for i in (1, last):
                x, y = rung(i)
                if comp[x] != comp[y]:
                    assert len(edges[y]) == 1 and len(edges[x]) == 2
                    delete_edge(edges, x, edges[x][0])
                    add_edge(edges, x, y)
                    steps["end switch"] += 1
                    break
            else:
                raise AssertionError("disconnected ladder")

def trim(order, pairs):
    """Try to remove the middle vertex of the first two sides.

    A surviving terminal is represented by a one-element tuple. Other
    nodes in a partial path are the newly made cells or exterior indices.
    """
    x, y, z = order[:3]
    tip = [cell(r, x, y, z) for r in (0, 1)]
    edges = {v: [] for v in tip}
    for i, pair in enumerate(pairs):
        edges[i] = []
        for port in pair:
            side, row = divmod(port, 2)
            if side in (x, y):
                add_edge(edges, i, tip[row])
            else:
                edges[(port,)] = []
                add_edge(edges, i, (port,))
    degrees = [len(edges[u]) for u in tip]
    if degrees in ([0, 2], [2, 0], [0, 0]):
        return None
    if 0 in degrees:
        add_edge(edges, *tip)
    for r, u in enumerate(tip):
        if len(edges[u]) == 1:
            end = (2*x+r,)
            edges[end] = []
            add_edge(edges, u, end)

    seen = set()
    reduced, segments = [], []
    for start in edges:
        if not isinstance(start, tuple) or start in seen:
            continue
        prv, u = None, start
        trace = []
        while True:
            seen.add(u)
            trace.append(u)
            neighbors = [v for v in edges[u] if v != prv]
            if not neighbors:
                break
            (v,) = neighbors
            prv, u = u, v
        reduced.append((start[0], u[0]))
        segments.append(trace[1:-1])
    if len(seen) < len(edges):
        return None
    return order[:1] + order[2:], reduced, segments


def expand(word, order, pairs, segments):
    result = []
    for j, x in enumerate(word):
        if not isinstance(x, int):
            result.append(x)
            continue
        a, b = (face(order, v) for v in pairs[x])
        prev = word[j-1] if j else None
        after = word[j+1] if j+1 < len(word) else None
        if (prev is None or a <= prev) and (after is None or b <= after):
            result.extend(segments[x])
        else:
            assert (prev is None or b <= prev) and (after is None or a <= after)
            result.extend(segments[x][::-1])
    return result


def special(order, pairs, labels):
    """A legal trim would give the alternating obstruction."""
    if not labels[0] or not labels[1]:
        steps["one vacancy"] += 1
        return horizontal(rotate(order, 0 if not labels[0] else 1), pairs)
    assert len(labels[0]) == len(labels[1]) == 1 and labels[0] != labels[1]
    # Put the cut between the two single marks.
    order = rotate(order, 1)
    loc, lab = ports(order, pairs)
    (r,) = lab[0]
    if loc[2*order[0]+r] == loc[2*order[1]+r]:
        steps["two singles, near"] += 1
        return horizontal(rotate(order, -1), pairs)
    steps["two singles, far"] += 1
    return horizontal(order, pairs)


def construct(m, pairs, *, boundary=False):
    """Build the order. For a boundary fan the input has m sides,
    m+1 rim sites and no contacts on the two axial end faces.
    """
    assert (m >= 1 if boundary else m >= 3)
    pairs = list(pairs)
    assert all(0 <= i < 2*m for pair in pairs for i in pair)
    if boundary and m == 1:
        ports((0,), pairs)
        return [bridge(0, 1)] + list(range(len(pairs)))
    if boundary:
        len_start, extra = m, len(pairs)
        pairs.append((2*m, 2*m+1))
        m += 1
    order = tuple(range(m))
    stack = []
    while True:
        m = len(order)
        loc, lab = ports(order, pairs)
        if m == 3:
            word = path_in_triangle(order, pairs)
            break
        if not pairs:
            steps["empty"] += 1
            upper, lower = fan(order)
            word = upper + lower[::-1]
            break
        if alternating(order, pairs):
            assert not stack and not boundary
            word = axial(order, pairs)
            break
        if len(pairs) == m and all(loc[2*v] == loc[2*v+1] for v in order):
            word = vertical(order, loc)
            break
        # A reduction acts on an ordered pair of consecutive sides.
        for i in range(m):
            u = rotate(order, i)
            reduced = trim(u, pairs)
            if reduced is None:
                continue
            new_order, matching, segments = reduced
            if alternating(new_order, matching):
                word = special(u, pairs, rotate(lab, i))
                break
            steps["trim"] += 1
            stack.append(reduced)
            order, pairs = new_order, matching
            word = None
            break
        else:
            # At an irreducible corner between singleton positions the
            # marks have the same row. Center a polygon fan there.
            i = next(i for i in range(m) if len(lab[i-1]) == len(lab[i]) == 1)
            word = ladder_path(rotate(order, i), pairs)
        if word is not None:
            break
    for data in reversed(stack):
        word = expand(word, *data)
    if boundary:
        word = [bridge(0, len_start) if x == extra else x for x in word]
    return word
