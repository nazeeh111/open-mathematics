"""Rooted triangulations and ports in a two-pole region. Python 3.10+.

A rim side has the label of its first vertex in cyclic order, starting at
zero. Region cells are frozensets. Vertex m is the inner site x and m+1
is the apex p. A port matching is a sequence of index pairs.
"""

from collections import Counter, defaultdict
from functools import cache
from itertools import combinations


def triangulations(a, b):
    """Triangulations of the interval [a,b] closed by the edge ba."""
    if b <= a + 1:
        yield ()
        return
    for j in range(a + 1, b):
        for left in triangulations(a, j):
            for right in triangulations(j, b):
                yield (frozenset((a, j, b)),) + left + right


def rooted(m):
    for t in triangulations(0, m - 1):
        for i in range(m - 2):
            yield t, (i,)
        for i, j in combinations(range(m - 2), 2):
            if len(t[i] & t[j]) == 2:
                yield t, (i, j)


def side(m, i):
    return frozenset((i, (i + 1) % m))


def columns(m, t):
    return tuple(f | {v} for f in t for v in (m, m + 1))


def templates(m, t, roots):
    """Full columns, then the fillings retaining part of the axial fan."""
    yield columns(m, t)
    seen = set()

    def go(u):
        if u in seen:
            return
        seen.add(u)
        rim = Counter(frozenset(e) for i in u for e in combinations(t[i], 2))
        axis = tuple(e | {m, m + 1} for e, n in rim.items() if n == 1)
        yield columns(m, [f for i, f in enumerate(t) if i not in u]) + axis
        for j in u.difference(roots):
            if sum(len(t[j] & t[i]) == 2 for i in u) == 1:
                yield from go(u - {j})

    yield from go(frozenset(range(len(t))))


def solver(m, cells):
    """Decide disjoint path covers by a direct search in the cell graph."""
    adjacent = [
        sum(1 << j for j, u in enumerate(cells) if len(v & u) == 3)
        for v in cells
    ]
    owners = []
    for i in range(m):
        port = side(m, i) | {m + 1}
        (j,) = (k for k, v in enumerate(cells) if port <= v)
        owners.append(j)

    @cache
    def paths(unused, todo):
        if not todo:
            return () if not unused else None
        (start, end), *rest = todo
        if not (unused >> start & 1 and unused >> end & 1):
            return None
        leftover = unused ^ (1 << start)
        if start == end:
            route = paths(leftover, tuple(rest))
            return ((start,),) + route if route is not None else None
        choices = adjacent[start] & leftover
        while choices:
            b = choices & -choices
            choices ^= b
            route = paths(leftover, ((b.bit_length() - 1, end), *rest))
            if route is not None:
                return ((start,) + route[0],) + route[1:]
        return None

    def find(pairs):
        links = tuple((owners[a], owners[b]) for a, b in pairs)
        route = paths((1 << len(cells)) - 1, links)
        if route is not None:
            assert sorted(i for path in route for i in path) == list(range(len(cells)))
            for path, (a, b) in zip(route, links):
                assert (path[0], path[-1]) == (a, b)
                assert all(len(cells[i] & cells[j]) == 3 for i, j in zip(path, path[1:]))
        return route

    return find


def word_test(m, t, roots, a, b):
    """The spine criterion for one requested passage. No mesh enumeration."""
    tree = defaultdict(list)
    for i, j in combinations(range(m - 2), 2):
        if len(t[i] & t[j]) == 2:
            tree[i].append(j)
            tree[j].append(i)
    for j in range(m):
        (i,) = (s for s, f in enumerate(t) if side(m, j) <= f)
        tree[i].append(~j)
        tree[~j].append(i)

    def flood(seed, avoid):
        seen = {seed}
        stack = [seed]
        while stack:
            v = stack.pop()
            for w in tree[v]:
                if w not in seen and w not in avoid:
                    stack.append(w)
                    seen.add(w)
        return seen

    path = [~a]
    while path[-1] != ~b:
        v = path[-1]
        (nxt,) = (j for j in tree[v] if j not in path and ~b in flood(j, {v}))
        path.append(nxt)

    turns, marks = [], []
    fork_count = 0
    for i, v in enumerate(path[1:-1]):
        (start,) = set(tree[v]) - {path[i], path[i + 2]}
        arm = flood(start, {v})
        signs = {0 < (~j - a) % m < (b - a) % m for j in arm if j < 0}
        (turn,) = signs
        turns.append(turn)
        # Internal nodes of the arm have two internal children at a
        # fork. Equivalently, no leaf is incident with such a node.
        fork = any(j >= 0 and all(k >= 0 for k in tree[j]) for j in arm)
        fork_count += int(fork)
        if fork or any(u == v or u in arm for u in roots):
            marks.append(i)
    return (not fork_count and len(turns) % 2 == 0) or (
        len(set(turns[min(marks):max(marks) + 1])) == 1
    )


def fan_centers(m, t, roots):
    """Construct centers by the two short ear rules of the paper."""
    if m <= 4:
        return set(range(m))
    tset = set(t) - {t[i] for i in roots}
    ears = {i for i in range(m) if frozenset(((i-1) % m, i, (i+1) % m)) in tset}
    good = set()
    for i in range(m):
        if (i-1) % m in ears and (i+1) % m in ears:
            good.add(i)
        if i in ears and (m == 5 or any(
            frozenset(((i-1) % m, (i+1) % m, (i+s) % m)) in tset for s in (-2, 2)
        )):
            good.add(i)
    return good


def fan_requests(m, center):
    """Exact paired contacts of each spanning path partition of a fan."""
    fan = tuple(frozenset((center, (center+j) % m, (center+j+1) % m, m+1))
                for j in range(1, m-1))
    owners = [[i for i in range(m) if side(m, i) <= t] for t in fan]

    def walk(l):
        if l == len(fan):
            yield ()
            return
        for r in range(l, len(fan)):
            for a in owners[l]:
                for b in owners[r]:
                    if l != r or a < b:
                        for rest in walk(r+1):
                            yield ((a, b),) + rest

    return tuple(walk(0))


def smoke(bound):
    for m in range(3, bound+1):
        totals = Counter()
        failures = Counter()
        misses = set()
        requests = [fan_requests(m, i) for i in range(m)]
        # One fixed first port suffices for the pair count since the
        # generator includes every cyclic relabeling.
        for t, roots in rooted(m):
            kind = len(roots)
            totals[kind] += 1
            searches = [solver(m, c) for c in templates(m, t, roots)]

            def routable(pairs):
                return any(search(pairs) is not None for search in searches)

            for j in range(1, m):
                ok = word_test(m, t, roots, 0, j)
                assert ok == routable(((0, j),)), (m, t, roots, j)
                if not ok:
                    misses.add((kind, j))
            good = fan_centers(m, t, roots)
            if not good:
                assert kind == 2 and m == 6
                failures[kind] += 1
                assert all(any(not routable(r) for r in seq) for seq in requests)
            else:
                for i in good:
                    assert all(routable(r) for r in requests[i]), (m, t, roots, i)
        expect = {(r, j) for r in (1, 2) for j in range(2, m-1)
                  if (m >= 5 and r == 2) or max(j-1, m-j-1) > 3}
        assert misses == expect, (m, misses, expect)
        print(f"{m} sides, {totals[1]} face roots, {totals[2]} edge roots, "
              f"{failures[2]} fan exceptions", flush=True)


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("through", type=int, nargs="?", default=7)
    smoke(parser.parse_args().through)
