"""Paired axial ends. Construct and check the traversal in the paper.

A lateral label 2*i+r is on face {-1-r, i, i+1}. The axial pair Z has
index len(matching) in the returned order. Other integers index matching
and each frozenset is a tetrahedron. All labels use the original sites.

Common cell, graph and ear operations adapted from paired-fans/pairs.py
in this project. No runtime dependencies on other project files.
"""

from collections import Counter
from itertools import pairwise, permutations, product
from random import Random

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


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
    labels = [{r for r in (0, 1) if 2 * v + r in result} for v in order]
    assert sum(map(len, labels)) == 2 * len(pairs)
    return result, labels


def fan(order):
    return [
        [cell(r, order[0], order[j], order[j + 1]) for j in range(1, len(order) - 1)]
        for r in (0, 1)
    ]


def owners(order, cells, pairs):
    by_face = {}
    for t in cells:
        for v in t:
            f = t - {v}
            if -1 in f or -2 in f:
                by_face[f] = t
    return [(by_face[face(order, i)], by_face[face(order, j)]) for i, j in pairs]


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
            end = (2 * x + r,)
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
        prev = word[j - 1] if j else None
        after = word[j + 1] if j + 1 < len(word) else None
        if (prev is None or a <= prev) and (after is None or b <= after):
            result.extend(segments[x])
        else:
            assert (prev is None or b <= prev) and (after is None or a <= after)
            result.extend(segments[x][::-1])
    return result


Z = object()
cases = Counter()


def terminal(order, matching):
    m = len(order) - 1
    edges = [bridge(x, y) for x, y in pairwise(order)]
    if not matching:
        cases["empty"] += 1
        return [Z] + edges
    if m <= 2:
        cases["short"] += 1
        middle = [edges[0], Z, edges[1]] if m == 2 else [edges[0], Z]
        for slot in permutations(range(m), len(matching)):
            if all(
                order[j] in {x // 2 for x in matching[k]} for k, j in enumerate(slot)
            ):
                return (
                    ([slot.index(0)] if 0 in slot else [])
                    + middle
                    + ([slot.index(1)] if 1 in slot else [])
                )
        raise AssertionError
    loc, labels = ports(order[:-1], matching)
    ladder = fan(order)
    C = bridge(order[0], order[-1])
    if len(matching) == m and all(loc[2 * x] == loc[2 * x + 1] for x in order[:-1]):
        cases["vertical"] += 1
        word = [loc[2 * order[0]]]
        for j in range(m - 1):
            word.extend((ladder[j % 2][j], loc[2 * order[j + 1]], ladder[1 - j % 2][j]))
        return word + [C, Z]
    # No ear is legal. Record the forced horizontal pairs, by row.
    fixed = []
    row = []
    for i in range(m - 1):
        Q = labels[i] | labels[i + 1]
        if len(Q) == 1:
            fixed.append(None)
            row.append(1 - next(iter(Q)))
        else:
            (d,) = (
                r
                for r in labels[i] & labels[i + 1]
                if loc[2 * order[i] + r] == loc[2 * order[i + 1] + r]
            )
            fixed.append(d)
            row.append(d)
    if len(matching) == m:
        cases["full"] += 1
        word = [Z]
        for i in range(m - 1):
            word.extend((edges[i], loc[2 * order[i] + row[i]]))
        return word + [edges[-1], loc[2 * order[0] + 1 - row[0]]]
    free = [
        R - {None if not i else fixed[i - 1], None if i == m - 1 else fixed[i]}
        for i, R in enumerate(labels)
    ]
    assert all(len(v) <= 1 for v in free) and sum(map(len, free)) % 2 == 0
    # Prefix parity controls the width of each gap.
    double = [sum(map(len, free[: i + 1])) % 2 for i in range(m - 1)]
    nodes = ladder[0] + ladder[1]
    G = {x: [] for x in nodes + [C, Z] + list(range(len(matching)))}
    add_edge(G, C, Z)
    for i, (x, y) in enumerate(owners(order, nodes, matching)):
        add_edge(G, x, i)
        add_edge(G, y, i)
    t = lambda i, r: ladder[r][i - 1]
    rung = lambda i: (t(i, 0), t(i, 1))
    for i in range(1, m - 1):
        for r in (0, 1):
            if fixed[i] != r and (double[i] or row[i] == r):
                add_edge(G, t(i, r), t(i + 1, r))
    for i in range(2, m - 1):
        if not double[i - 1] and not double[i]:
            add_edge(G, *rung(i))
    if fixed[0] is not None:
        d = fixed[0]
        delete_edge(G, t(1, d), loc[2 * order[0] + d])
        if not free[0]:
            add_edge(G, *rung(1))
    if free[-1]:
        add_edge(G, C, t(m - 1, 1 - next(iter(free[-1]))))
    else:
        add_edge(G, *rung(m - 1))
        add_edge(G, C, t(m - 1, 1 - row[-1]))
    assert sorted(len(x) for x in G.values()) == [1, 1] + [2] * (len(G) - 2)
    cases["ladder"] += 1
    # Merge components across two direct edges or at the first endpoint.
    while True:
        comp = components(G)
        if len(set(comp.values())) == 1:
            return order_graph(G)
        for i in range(1, m - 1):
            a, b = rung(i)
            x, y = rung(i + 1)
            if comp[a] != comp[b] and x in G[a] and y in G[b]:
                delete_edge(G, a, x)
                delete_edge(G, b, y)
                add_edge(G, x, y)
                add_edge(G, a, b)
                cases["rail"] += 1
                break
        else:
            assert fixed[0] is None
            b = t(1, row[0])
            a = t(1, 1 - row[0])
            assert comp[a] != comp[b] and len(G[b]) == 1
            delete_edge(G, a, G[a][0])
            add_edge(G, a, b)
            cases["end"] += 1


def construct_tied(m, matching):
    end = len(matching)
    order = tuple(range(m + 1))
    stack = []
    while len(order) > 3 and matching:
        for i in range(len(order) - 2):
            data = trim(rotate(order, i), matching)
            if data is None:
                continue
            stack.append(data)
            reduced, matching, _ = data
            order = rotate(reduced, reduced.index(0))
            cases["trim"] += 1
            break
        else:
            break
    word = terminal(order, matching)
    for data in reversed(stack):
        word = expand(word, *data)
    return [end if x is Z else x for x in word]


s = frozenset
poles = s((-1, -2))


def partitions(L, partial):
    if not L:
        yield ()
        return
    a = L[0]
    if partial:
        yield from partitions(L[1:], partial)
    for j, b in enumerate(L[1:], 1):
        for rest in partitions(L[1:j] + L[j + 1 :], partial):
            yield ((a, b),) + rest


def surfaces(m, fan):
    sides = [s((i, (i + 1) % (m + int(fan)), p)) for i in range(m) for p in (-1, -2)]
    if fan:
        sides.extend((poles | {0}, poles | {m}))
    return sides


def orient(seq, i, ends):
    a, b = ends
    left, right = (
        (seq[i - 1] if i else None),
        (seq[i + 1] if i + 1 < len(seq) else None),
    )
    assert left is None or isinstance(left, s)
    assert right is None or isinstance(right, s)
    if (left is None or a <= left) and (right is None or b <= right):
        return True
    assert (left is None or b <= left) and (right is None or a <= right)
    return False


def check(m, matching):
    # Verify cell geometry combinatorially and read the marked contacts afresh.
    ports = list(surfaces(m, True))
    word = construct_tied(m, matching)
    matching = list(matching) + [(2 * m, 2 * m + 1)]
    assert len(set(word)) == len(word)
    assert {x for x in word if isinstance(x, int)} == set(range(len(matching)))
    for i, x in enumerate(word):
        if isinstance(x, int):
            orient(word, i, [ports[q] for q in matching[x]])
        elif i and not isinstance(word[i - 1], int):
            assert len(x & word[i - 1]) == 3
    cells = {x for x in word if isinstance(x, s)}
    assert len(cells) <= 2 * m - 1
    F = Counter(x - {p} for x in cells for p in x)
    assert set(ports) == {f for f, c in F.items() if c == 1} and max(F.values()) <= 2
    # The axial cells form a chain. The gap between consecutive retained
    # rim sites is filled by mirrored copies of one polygon triangulation.
    chain = sorted(sorted(t - poles) for t in cells if poles <= t)
    assert chain[0][0] == 0 and chain[-1][1] == m
    assert all(c[1] == d[0] for c, d in pairwise(chain))
    rest = cells - {t for t in cells if poles <= t}
    for i, j in chain:
        verts = list(range(i, j + 1))
        while len(verts) > 2:
            k = next(
                h
                for h in range(1, len(verts) - 1)
                if s((-1, *verts[h - 1 : h + 2])) in rest
            )
            for p in poles:
                rest.remove(s((p, *verts[k - 1 : k + 2])))
            verts.pop(k)
    assert not rest


def words(n):
    # After discarding vacancies and all-vertical inputs, every adjacency
    # touching a full position has one prescribed horizontal pair.
    for word in product((1, 2, 3), repeat=n):
        if word.count(3) % 2 != n % 2:
            continue
        labels = {2 * i + r for i, x in enumerate(word) for r in (0, 1) if x & (1 << r)}
        active = [([], labels)]
        for i, (x, y) in enumerate(pairwise(word)):
            if not x & y:
                active = []
                break
            if max(x, y) == 3:
                available = [
                    (2 * i + r, 2 * i + 2 + r) for r in (0, 1) if x & y & (1 << r)
                ]
                active = [
                    (q + [p], remain - set(p))
                    for q, remain in active
                    for p in available
                    if set(p) <= remain
                ]
                if not active:
                    break
        for q, extra in active:
            for other in partitions(sorted(extra), False):
                yield q + list(other)


if __name__ == "__main__":
    for m, expected in enumerate((2, 10, 76, 764, 9496, 140152), 1):
        count = 0
        for q in partitions(list(range(2 * m)), True):
            check(m, q)
            count += 1
        assert count == expected
        print(m, "sectors,", count, "partial matchings", flush=True)
    print("Operations:", dict(cases), flush=True)
    cases.clear()
    for m in range(3, 10):
        count = 0
        for q in words(m):
            check(m, q)
            count += 1
        print(m, "sectors,", count, "residual lists", flush=True)
    assert cases["trim"] == 0
    print("Residual operations:", dict(cases), flush=True)

    rng = Random(8248)
    for m in (7, 12, 27, 44):
        for _ in range(30):
            labels = rng.sample(range(2 * m), 2 * rng.randrange(m + 1))
            check(m, list(zip(labels[::2], labels[1::2])))
    print("120 longer inputs checked")
