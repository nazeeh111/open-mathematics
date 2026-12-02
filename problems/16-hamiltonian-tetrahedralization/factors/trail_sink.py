"""Check a forward-flip obstruction to finding a spanning trail."""
import json
from collections import Counter, deque
from itertools import combinations
from pathlib import Path
from runpy import run_path

ROOT = Path(__file__).resolve().parents[1]
SEARCH = run_path(str(ROOT / "hard-search/search.py"))
ORACLE = run_path(str(ROOT / "obstruction/enumerate.py"))


def pyramid():
    # Six boundary points in cyclic order and the apex.
    points = [(2, 0, 0), (1, 2, 0), (-1, 2, 0), (-2, 0, 0),
              (-1, -2, 0), (1, -2, 0), (0, 0, 3)]
    triangles = [(0, 2, 4), (0, 1, 2), (2, 3, 4), (0, 4, 5)]
    cells = sorted(tuple(sorted(tri + (6,))) for tri in triangles)
    tets, compatible, interior, incidence = ORACLE["complex_data"](points)
    all_meshes = list(ORACLE["triangulations"](compatible, interior, incidence))
    assert tuple(sorted(tets.index(c) for c in cells)) in all_meshes
    graph = SEARCH["dual"](cells)
    geometry = SEARCH["Geometry"](points)
    assert all(geometry.flip(cells[i], cells[j]) is None
               for i, row in enumerate(graph) for j in row if i < j)
    assert sorted(map(len, graph)) == [1, 1, 1, 3]
    assert len(all_meshes) == 14
    good = sum(ORACLE["path_in_dual"]([tets[i] for i in mesh]) is not None
               for mesh in all_meshes)
    print(f"Hexagonal pyramid: {len(all_meshes)} meshes, {good} Hamiltonian; "
          "chosen claw has three leaves and no forward flip.")


def uniform_sink():
    data = json.loads(Path(__file__).with_name("trail-sink.json").read_text())
    points = data["points"]
    cells = list(map(tuple, data["cells"]))
    geometry = SEARCH["Geometry"](points)
    n = len(points)
    determinants = {quad: geometry.side(quad[:3], quad[3])
                    for quad in combinations(range(n), 4)}
    assert all(determinants.values())
    # Each tangent plane to the paraboloid exposes its point strictly.
    assert all(z == x*x + y*y for x, y, z in points)
    tets, compatible, interior, incidence = ORACLE["complex_data"](points)
    meshes = [frozenset(tets[i] for i in mesh)
              for mesh in ORACLE["triangulations"](compatible, interior, incidence)]
    target = frozenset(cells)
    assert target in meshes
    adj = SEARCH["dual"](cells)
    middle = (0, 2, 5)
    ears = ((1, 6), (3, 7), (4, 8))
    expected = [set() for _ in cells]
    for triangle in [middle, *((v, *pair) for v, pair in zip(middle, ears))]:
        for i, j in combinations(triangle, 2):
            expected[i].add(j)
            expected[j].add(i)
    assert adj == expected
    # Each ear attaches at just one middle node, forcing an endpoint there
    # or in the ear to cover its two other cells. Three distinct ends are needed.
    assert ORACLE["path_in_dual"](cells) is None
    assert all(len(row) % 2 == 0 for row in adj)
    assert all(geometry.flip(cells[i], cells[j]) is None
               for i, row in enumerate(adj) for j in row if i < j)

    # Independently generate every circuit move from its five strict minors.
    moves = []
    for support in combinations(range(n), 5):
        circuit = [support[:i] + support[i+1:] for i in range(5)]
        pos = frozenset(t for i, t in enumerate(circuit) if (-1)**i * determinants[t] > 0)
        neg = frozenset(circuit) - pos
        moves.append((pos, neg) if len(pos) == 2 else (neg, pos))
    assert all(len(left) == 2 and len(right) == 3 for left, right in moves)
    sinks = [m for m in meshes if not any(left <= m for left, _ in moves)]
    assert target in sinks
    positives = {m for m in meshes if ORACLE["path_in_dual"](sorted(m)) is not None}
    repairs = [target - right | left for left, right in moves if right <= target]
    assert len(repairs) == 4 and all(m in positives for m in repairs)
    assert (len(meshes), len(positives), len(sinks), len(positives.intersection(sinks))) == (
        131, 124, 9, 7)
    print("Uniform eight-vertex hull: 131 meshes, 124 Hamiltonian; "
          "nine forward sinks, seven Hamiltonian. Each of the chosen sink's "
          "four inverse flips gives a Hamiltonian mesh.")


def triangle_tree(depth):
    """Realizable by edge insertions at boundary pairs of the designated cells."""
    if depth < 1:
        raise ValueError("expected positive depth")
    # Three tetrahedra around the pole edge of a triangular bipyramid.
    cells = [(0, 1, 2, 3), (0, 1, 3, 4), (0, 1, 2, 4)]
    level = list(range(3))
    blocks = [set(level)]
    next_label = 5
    insertions = {}
    for _ in range(depth):
        incidence = Counter(f for t in cells for f in combinations(t, 3))
        following = []
        for i in level:
            boundary = [f for f in combinations(cells[i], 3) if incidence[f] == 1]
            assert len(boundary) == 2 and len(set(boundary[0]) & set(boundary[1])) == 2
            j = len(cells)
            insertions[i] = (next_label, j, j+1)
            cells.extend(tuple(sorted((*f, next_label))) for f in boundary)
            blocks.append({i, j, j+1})
            following.extend((j, j+1))
            next_label += 1
        level = following
    # Rebuild paths on the final true boundary. Their vertices are triangles.
    def routes(cell, poles, rim):
        z, child0, child1 = insertions[cell]
        def face(*vertices):
            return tuple(sorted(vertices))
        if child0 not in insertions:
            port = [[face(p, x, z) for x in rim] for p in poles]
            a = [[port[i][0], port[1-i][0], port[1-i][1], port[i][1]] for i in (0, 1)]
            b = [[port[0][j], port[0][1-j], port[1][1-j], port[1][j]] for j in (0, 1)]
            return a, b, port
        children = [next(i for i in (child0, child1) if p in cells[i]) for p in poles]
        sub = [routes(i, rim, (p, z)) for i, p in zip(children, poles)]
        a = [sub[i][2][0] + sub[1-i][1][1] + sub[i][2][1][::-1] for i in (0, 1)]
        b = [sub[0][0][j] + sub[1][0][j][::-1] for j in (0, 1)]
        c = [sub[i][1][0] for i in (0, 1)]
        return a, b, c

    cycle = []
    for i, rim in enumerate(((2, 3), (3, 4), (4, 2))):
        a, b, c = routes(i, (0, 1), rim)
        cycle += a[0]
    faces = Counter(f for t in cells for f in combinations(t, 3))
    assert len(cycle) == len(set(cycle)) and set(cycle) == {f for f in faces if faces[f] == 1}
    assert all(len(set(x) & set(y)) == 2 for x, y in zip(cycle, cycle[1:]+cycle[:1]))
    adj = SEARCH["dual"](cells)
    model = [set() for _ in cells]
    for tri in blocks:
        for i, j in combinations(tri, 2):
            model[i].add(j)
            model[j].add(i)
    assert adj == model
    tree = [set() for _ in blocks]
    containing = {}
    for block_id, block in enumerate(blocks):
        for node in block:
            if node in containing:
                previous = containing[node]
                tree[block_id].add(previous)
                tree[previous].add(block_id)
            containing[node] = block_id
    assert sum(map(len, tree)) == 2*(len(tree)-1)
    def farthest(start):
        queue = deque([(start, -1, 0)])
        while queue:
            v, parent, dist = queue.popleft()
            queue.extend((w, v, dist+1) for w in tree[v] if w != parent)
        return v, dist
    endpoint, _ = farthest(0)
    _, diameter = farthest(endpoint)
    tips = sum(len(row) == 1 for row in tree)
    # A simple path can use edges only in a block-tree chain. A chain with
    # diameter+1 triangles has 2*diameter+3 nodes. This maximum is attained
    # by visiting the third vertex between the two shared vertices at each
    # middle block, and taking both private vertices at the ends.
    assert (tips, diameter) == (3*2**(depth-1), 2*depth)
    assert (next_label, len(cells)) == (3*2**depth+2, 6*2**depth-3)
    return next_label, len(cells), tips, 2*diameter+3


if __name__ == "__main__":
    pyramid()
    uniform_sink()
    for h in (1, 2, 3, 6):
        print("Uniform realizable family (vertices, cells, terminal triangles, longest path):",
              triangle_tree(h))
