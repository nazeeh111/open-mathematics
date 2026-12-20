"""Independent signed boundary enumeration on the twenty-point sphere."""
from itertools import combinations
from collections import defaultdict


def orient(points, cell):
    a, b, c, d = (points[v] for v in cell)
    x, y, z = (p-q for p, q in zip(b, a))
    i, j, k = (p-q for p, q in zip(c, a))
    l, m, n = (p-q for p, q in zip(d, a))
    return x*(j*n-k*m) - y*(i*n-k*l) + z*(i*m-j*l)


def enumerate_supported(points, chosen):
    labels = range(len(points))
    need, cells, faces = {}, {}, defaultdict(set)
    for f in combinations(labels, 3):
        S = {orient(points, (*f, i)) for i in labels if i not in f}
        if min(S) > 0 or max(S) < 0:
            need[f] = 1 if min(S) > 0 else -1
    assert len(need) == 36
    for t in combinations(labels, 4):
        d = orient(points, t)
        if not d:
            continue
        sides = {f: (1 if orient(points, (*f, x)) > 0 else -1)
                 for x in t for f in [tuple(v for v in t if v != x)]}
        if not (sides.keys() & need.keys() or t == chosen):
            continue
        cells[t] = sides
        for f, bit in sides.items():
            faces[f, bit].add(t)
    dead = {}
    answer = set()
    nodes = 0

    def visit(req, used, available):
        nonlocal nodes
        nodes += 1
        if not req:
            assert used not in answer
            answer.add(used)
            return
        opts = min((faces[it] & available for it in req.items()), key=len)
        if chosen and not used:
            opts = {chosen}
        for t in opts:
            if t not in dead:
                block = {t}
                for f, sign in cells[t].items():
                    block.update(faces[f, sign])
                dead[t] = block
            todo = req.copy()
            for f, sign in cells[t].items():
                if f in todo:
                    if todo.pop(f) != sign:
                        break
                else:
                    todo[f] = -sign
            else:
                visit(todo, used | {t}, available - dead[t])

    visit(need, frozenset(), cells.keys())
    print("direct enumeration:", chosen, nodes, "nodes,", len(answer), "meshes")
    return answer
