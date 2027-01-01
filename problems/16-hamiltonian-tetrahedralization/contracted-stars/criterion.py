"""Compare the short-cycle test against direct vertex deletion."""

from collections import Counter
from itertools import combinations

from family import edge, edges, neighbors, sides


def cylinder(m, n):
    """n staggered m-gons, with a fan to each of two poles."""
    triangles = []
    for i in range(m):
        j = (i + 1) % m
        triangles.append((n * m, i, j))
        triangles.append((n * m + 1, (n - 1) * m + i, (n - 1) * m + j))
        for t in range(n - 1):
            a, b = t * m + i, t * m + j
            triangles.extend([(a, b, a + m), (b, a + m, b + m)])
    return triangles


def separation(graph):
    """0 if not polyhedral, 1 with a substantial cut, 2 otherwise."""
    n = len(graph)
    a = {u: i for i, u in enumerate(graph)}
    near = [sum(1 << a[v] for v in graph[u]) for u in graph]
    for k in (2, 3):
        for cut in combinations(range(n), k):
            alive = ((1 << n) - 1) ^ sum(1 << x for x in cut)
            todo, reached = alive & -alive, 0
            while todo:
                x = todo & -todo
                reached |= x
                todo = (todo | near[x.bit_length() - 1]) & alive & ~reached
            other = alive ^ reached
            if other:
                if k == 2:
                    return 0
                if reached & (reached - 1) and other & (other - 1):
                    return 1
    return 2


def true_answer(faces, u):
    n = neighbors(faces)
    rest = {v: vs - u for v, vs in n.items() if v not in u}
    if separation(rest) == 0:
        return 0
    nodes = []
    for j, f in enumerate(faces):
        q = set(f) & u
        if q:
            (a,) = q
            nodes.append(a)
        else:
            nodes.append(-j - 1)
    graph = {v: set() for v in nodes}
    for i, j in edges(faces).values():
        a, b = nodes[i], nodes[j]
        if a != b:
            graph[a].add(b)
            graph[b].add(a)
    assert len(graph) >= 7
    return separation(graph)


def cycles(faces):
    near = neighbors(faces)
    inc = edges(faces)

    def info(path):
        rim = set(sides(path))
        row = inc[edge(*path[:2])]
        regions = []
        for i in row:
            seen = {i}
            q = [i]
            for v in q:
                for e in sides(faces[v]):
                    if e in rim:
                        continue
                    (j,) = set(inc[e]) - {v}
                    if j not in seen:
                        seen.add(j)
                        q.append(j)
            inside = {u for j in seen for u in faces[j]} - set(path)
            regions.append((inside, seen))
        assert regions[0][1] | regions[1][1] == set(range(len(faces)))
        return set(path), regions

    def visit(path):
        if len(path) >= 3 and path[0] in near[path[-1]] and path[1] < path[-1]:
            yield info(path)
        if len(path) < 6:
            for b in near[path[-1]]:
                if b > path[0] and b not in path:
                    yield from visit([*path, b])

    for v in near:
        yield from visit([v])


def check(m, n, full=False):
    f = cylinder(m, n)
    cs = list(cycles(f))
    g = neighbors(f)
    assert all(not a or not b for w, ((a, _), (b, _)) in cs if len(w) == 3)
    if m >= 5:
        assert all(not a or not b for w, ((a, _), (b, _)) in cs if len(w) == 4)
    pool = sorted(g) if full else list(range(m, m + m))
    stats = Counter()
    for k in range(len(pool) + 1):
        for row in combinations(pool, k):
            u = set(row)
            if any(u & g[x] for x in u):
                continue
            actual = true_answer(f, u)
            small = short = 2
            ordinary = {j for j, t in enumerate(f) if not u.intersection(t)}
            for w, regions in cs:
                if len(w) == 4 and len(w & u) == 2 and all(s for s, _ in regions):
                    small = 0
                    break
                if len(w - u) != 3:
                    continue
                if min(len(a & u) + len(ordinary & b) for a, b in regions) > 1:
                    small = 1
                if (
                    m >= 5
                    and len(w) >= 5
                    and not any(
                        len(a) <= len(w) - 4
                        or (
                            len(w) == 6
                            and len(a) == 3
                            and all(len(g[x] & w & u) == 2 for x in a)
                        )
                        for a, _ in regions
                    )
                ):
                    short = 1
            assert small == actual, (m, n, u, small, actual)
            assert m < 5 or short == actual
            stats[actual] += 1
    print(
        m, n, "nonpolyhedral, substantial cut, essential", *[stats[j] for j in range(3)]
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Keep Python assertions enabled.")
    check(5, 2, True)
    for width in (4, 5, 6):
        check(width, 3)
