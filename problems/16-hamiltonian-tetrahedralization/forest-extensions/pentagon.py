"""Direct pentagon requests and repairs by omitting ordinary triangles.

The five rim sites are numbered 0 to 4 in cyclic order. Port i is based
on the edge from i to i+1. The tuples (a,b,c,d) denote ab|cd. A corner of
an omitted triangle is precolored, with one of its edges suppressed for
the forest test. These suppressions are combinatorial only.
"""

from itertools import combinations, product

from extension import extendible, solve


def graph_from_faces(n, faces):
    graph = [set() for _ in range(n)]
    for face in faces:
        for x, y in zip(face, face[1:] + face[:1]):
            graph[x].add(y)
            graph[y].add(x)
    return graph


def questions():
    for mask in range(1, 16):
        colors = {i: (mask >> i) & 1 for i in range(5)}
        p = [i for i in range(5) if colors[i] != colors[(i + 1) % 5]]
        if len(p) == 2:
            yield tuple(p), colors, None
        else:
            a, b, c, d = p
            yield (a, b, c, d), colors, ((a + 1) % 5, (c + 1) % 5)
            yield (a, d, b, c), colors, ((b + 1) % 5, (d + 1) % 5)


def peel(input_graph, protected):
    graph = [set(s) for s in input_graph]
    removed = []
    todo = [x for x in range(len(graph)) if x not in protected and len(graph[x]) < 4]
    for x in todo:
        old = sorted(graph[x])
        removed.append((x, old))
        for y in old:
            graph[y].remove(x)
            if y not in protected and len(graph[y]) == 3:
                todo.append(y)
        graph[x].clear()
    high = [x for x, row in enumerate(graph) if x not in protected and len(row) > 4]
    return graph, high, removed


def one_question(graph, question, omit=(), *, color=False):
    _request, boundary, join = question
    work = [set(s) for s in graph]
    if join:
        u, v = join
        assert v not in graph[u] and boundary[v] == boundary[u]
        work[u].add(v)
        work[v].add(u)
    used = set()
    for face in omit:
        assert len(face) == 3
        edges = {frozenset(e) for e in combinations(face, 2)}
        assert not used & edges
        used.update(edges)
        u, v, _ = face
        work[u].remove(v)
        work[v].remove(u)
    protected = set(boundary).union(*omit)
    core, high, removed = peel(work, protected)
    for pattern in product((0, 1), repeat=len(omit)):
        fixed = boundary.copy()
        if any(
            fixed.setdefault(x, c) != c for face, c in zip(omit, pattern) for x in face
        ):
            continue
        for bits in product((0, 1), repeat=len(high)):
            seed = {**fixed, **dict(zip(high, bits))}
            lists = {x: {0, 1} for x in range(len(graph)) if x not in seed}
            if not extendible(core, seed, lists):
                continue
            if not color:
                return True
            solution = solve(core, seed, lists)
            for x, old in reversed(removed):
                solution[x] = int(sum(solution[y] == 0 for y in old) >= 2)
            return solution
    return None if color else False


def table(graph):
    return {q[0] for q in questions() if one_question(graph, q)}
