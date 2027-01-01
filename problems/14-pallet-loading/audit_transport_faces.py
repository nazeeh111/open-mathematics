"""Independent checks of the plane graphs, using local label comparisons.

No detours through tiles are needed to certify equality of based-loop words.
I compare two systems of labels on the tile skeleton by propagating their
relative change of frame along every edge. Coordinates in the embedding
are in eighths of a unit.
"""

from collections import Counter, defaultdict, deque
from fractions import Fraction
from random import Random

from audit_transport_shells import dimensions, label, layer_counts, require, tiles


def midpoint(x, y):
    return 8 * x, 8 * y + 4


def center(x, y):
    return 8 * x + 4, 8 * y + 4


def draw(w, h, d, t, boxes, vacancies):
    # Distinguished orientation has width d and height t.
    c = pow(t, -1, d)
    weights = {}
    colors = {}
    marked = set()

    def edge(u, v, x, value=c):
        require(u[0] < v[0] and (u, v) not in weights)
        colors[u, v] = x % d
        weights[u, v] = value % d

    for x, y, a, b in boxes:
        require({a, b} == {d, t})
        u, v = (8 * x + 2, 8 * y + 4 * b), (8 * (x + a) - 2, 8 * y + 4 * b)
        for j in range(y, y + b):
            edge(midpoint(x, j), u, x)
            edge(v, midpoint(x + a, j), x + a)
        if a == d:
            edge(u, v, x, 1)
    for x, y in vacancies:
        u, v = (8 * x + 3, 8 * y + 4), (8 * x + 5, 8 * y + 4)
        marked.update((u, v))
        edge(midpoint(x, y), u, x)
        edge(v, midpoint(x + 1, y), x + 1)
    u, v = (-2, 4 * h), (8 * w + 2, 4 * h)
    for j in range(h):
        edge(u, midpoint(0, j), 0)
        edge(midpoint(w, j), v, w)
    for a, b, x in (((-4, 4 * h), u, 0), (v, (8 * w + 4, 4 * h), w)):
        edge(a, b, x, h * c)
    marked.update(((-4, 4 * h), (8 * w + 4, 4 * h)))
    return weights, colors, marked


def graph(edges, colors, marked, d):
    neighbors = defaultdict(list)
    shade = {}
    totals = Counter()
    for (u, v), w in edges.items():
        for p, q, value in ((u, v, w), (v, u, -w)):
            neighbors[p].append(q)
            shade.setdefault(p, colors[u, v])
            require(colors[u, v] == shade[p])
            totals[p] += value
    for u, val in totals.items():
        if u in marked:
            require(len(neighbors[u]) == 1)
        else:
            require(val % d == 0, "flow conservation", u, val)
    components = []
    seen = set()
    for p in neighbors:
        if p in seen:
            continue
        stack = [p]
        part = {p}
        while stack:
            u = stack.pop()
            for v in neighbors[u]:
                if v not in part:
                    part.add(v)
                    stack.append(v)
        seen.update(part)
        components.append(part)
    return neighbors, components


def turn(u, p):
    x, y = p[0] - u[0], p[1] - u[1]
    return x < 0, Fraction(y, x)


def faces(vertices, neighbors):
    previous = {}
    for p in vertices:
        around = sorted(neighbors[p], key=lambda u: turn(p, u))
        for i, q in enumerate(around):
            previous[q, p] = around[i - 1]
    walked = set()
    result = []
    for step in previous:
        if step in walked:
            continue
        face = []
        u, v = step
        while (u, v) not in walked:
            walked.add((u, v))
            face.append((u, v))
            u, v = v, previous[u, v]
        require((u, v) == step)
        if sum(a * f - b * e for (a, b), (e, f) in face) > 0:
            result.append(face)
    require(len(result) == len(previous) // 2 - len(vertices) + 1, "Euler")
    return result


def enclosing(face, points):
    x0, y0 = map(min, zip(*(u for u, _ in face)))
    x1, y1 = map(max, zip(*(u for u, _ in face)))
    for x, y in points:
        if not (x0 < x < x1 and y0 < y < y1):
            continue
        crossings = 0
        for (a, b), (e, f) in face:
            if min(b, f) <= y < max(b, f):
                crossings += ((f - b) * (x - a) < (e - a) * (y - b)) == (b < f)
        if crossings % 2:
            yield x, y


def shell_count(neighbors, parts, polygons, holes, marked, d, q, stats):
    # Check the two independent lower counts used by double counting.
    incidence = Counter()
    essential = set()
    for i, (part, boundaries) in enumerate(zip(parts, polygons)):
        if not part.isdisjoint(marked):
            stats["anchored"] += 1
            continue
        for face in boundaries:
            enclosed = list(enclosing(face, holes))
            if not enclosed:
                continue
            essential.add(i)
            stats["nonempty enclosed faces"] += 1
            require(len(enclosed) >= d)
            classes = Counter((x // 8) % d for x, _ in enclosed)
            require(len({classes[j] % d for j in range(d)}) == 1)
            for x, y in enclosed:
                strands = sum(1 for u in part for v in neighbors[u] if u[0] < x < v[0])
                require(strands >= d and strands % d == 0, "cut", strands)
                incidence[x, y] += 1
    require(max(incidence.values(), default=0) <= q)
    require(len(essential) * d <= q * len(holes))
    stats["essential"] += len(essential)
    stats["max nesting"] = max(stats["max nesting"], *incidence.values(), 0)
    return essential


def edge_dir(u, v):
    return ((u, v), 1) if u[0] < v[0] else ((v, u), -1)


def opening(edges, face, candidate, d, stats):
    current = Counter()
    for u, v in face:
        key, sign = edge_dir(u, v)
        current[key] += sign
    require(all(abs(n) <= 1 for n in current.values()))
    require(abs(current[candidate]) == 1)
    if 0 in current.values():
        stats["bridge faces"] += 1
    delta = -current[candidate] * edges[candidate]
    for key, sign in current.items():
        edges[key] = (edges[key] + delta * sign) % d
    require(edges.pop(candidate) == 0)
    stats["opened"] += 1
    stats["nonzero circulations"] += bool(delta)


def open_faces(edges, faces_of_part, obstacles, d, stats):
    # Traverse the dual graph outward from all protected faces. As faces
    # are opened toward an already treated parent, every still unprocessed
    # facial boundary remains the original one, even at repeated edges.
    dual = defaultdict(list)
    todo = set()
    for i, f in enumerate(faces_of_part):
        for u, v in f:
            dual[edge_dir(u, v)[0]].append(i)
        if not any(enclosing(f, obstacles)):
            todo.add(i)
    neighbors = defaultdict(list)
    for e, pair in dual.items():
        if len(pair) == 1:
            pair.append(-1)
        j, k = pair
        if j != k:
            neighbors[j].append((e, k))
            neighbors[k].append((e, j))
    roots = deque(i for i in neighbors if i not in todo)
    while roots:
        i = roots.popleft()
        for e, j in neighbors[i]:
            if j in todo:
                opening(edges, faces_of_part[j], e, d, stats)
                roots.append(j)
                todo.remove(j)
    require(not todo)


def skeleton(boxes, holes):
    links = set()
    for x, y, w, h in boxes + [(i, j, 1, 1) for i, j in holes]:
        for i in (x, x + w):
            for j in range(y, y + h):
                links.add(((i, j), (i, j + 1)))
        for j in (y, y + h):
            for i in range(x, x + w):
                links.add(((i, j), (i + 1, j)))
    neighbors = defaultdict(list)
    for u, v in links:
        neighbors[u].append(v)
        neighbors[v].append(u)
    return neighbors


def compare(neighbors, holes, edges, d, t, stats):
    # Original labels B, changed labels A. Equality for every based loop is
    # equivalent to the existence of C at all vertices, C(root) = 1, with
    # A(e) C(v) = C(u) B(e) for every edge e from u to v.
    right = {
        u: value for (u, v), value in edges.items() if u[0] % 8 == 0 and u[1] % 8 == 4
    }
    root = (0, 0)
    gauge = {root: ()}
    queue = deque([root])
    while queue:
        u = queue.popleft()
        x, y = u
        for v in neighbors[u]:
            if v[1] == y:
                expected = gauge[u]  # Horizontal steps normalize to the identity.
            else:
                c = right.get(midpoint(x, min(y, v[1])), 0)
                dy = v[1] - y
                a_inverse = ((0, x), (1, -dy * t * c), (0, -x))
                b = ((0, x), (1, dy), (0, -x))
                expected = label(d, a_inverse + gauge[u] + b)
            if v in gauge:
                require(gauge[v] == expected, "loop discrepancy", u, v)
            else:
                gauge[v] = expected
                queue.append(v)
    require(len(gauge) == len(neighbors))
    for corner in holes:
        require(not gauge[corner], "vacancy path discrepancy", corner)
    stats["independent based loops"] += (
        sum(map(len, neighbors.values())) // 2 - len(gauge) + 1
    )
    stats["vacancy paths"] += len(holes)
    stats["changed frames"] += sum(bool(g) for g in gauge.values())


def check(w, h, a, b, boxes, stats, shells=None):
    occupied = set()
    for x, y, u, v in boxes:
        for i in range(x, x + u):
            for j in range(y, y + v):
                require((i, j) not in occupied and 0 <= i < w and 0 <= j < h)
                occupied.add((i, j))
    vacancies = {(i, j) for i in range(w) for j in range(h)} - occupied
    corners = {center(x, y) for x, y in vacancies}
    order = skeleton(boxes, vacancies)
    for d, t in ((a, b), (b, a)):
        q = h // (a * b)
        weights, colors, terminals = draw(w, h, d, t, boxes, vacancies)
        adj, parts = graph(weights, colors, terminals, d)
        panels = [faces(part, adj) for part in parts]
        essential = shell_count(adj, parts, panels, corners, terminals, d, q, stats)
        if d == a and shells is not None:
            require(
                len(essential) == shells,
                "unexpected enclosing count",
                len(essential),
                shells,
            )
        active = [
            i
            for i, part in enumerate(parts)
            if i in essential or not part.isdisjoint(terminals)
        ]
        keep = set().union(*(parts[i] for i in active))
        old = weights
        weights = {e: v for e, v in old.items() if e[0] in keep}
        stats["discarded"] += len(parts) - len(active)
        compare(order, vacancies, weights, d, t, stats)
        for i in active:
            obstacles = corners.union({next(iter(parts[j])) for j in active if j != i})
            open_faces(weights, panels[i], obstacles, d, stats)
        adj, reduced = graph(weights, colors, terminals, d)
        f = sum(len(faces(part, adj)) for part in reduced)
        require(len(reduced) == len(active))
        require(f <= len(reduced) + len(corners) + 2)
        compare(order, vacancies, weights, d, t, stats)
        stats["graphs"] += 1


def examples():
    yield 5, 5, 2, 3, [(0, 0, 3, 2), (3, 0, 2, 3), (2, 3, 3, 2), (0, 2, 2, 3)], None
    for d, q in ((3, 2), (3, 4), (3, 6), (4, 2), (5, 2), (5, 4), (7, 2)):
        w, h = dimensions(d, q)
        yield w, h, d, d + 1, list(tiles(d, next(layer_counts(d, q)))), q
    rng = Random(55)
    for a, b in ((2, 3), (2, 5), (3, 4), (4, 5), (5, 7)):
        for n in range(24):
            w, h = rng.randint(1, 16), rng.randint(1, 18)
            boxes, used = [], set()
            options = [
                (i, j, u, v)
                for u, v in ((a, b), (b, a))
                for i in range(w - u + 1)
                for j in range(h - v + 1)
            ]
            rng.shuffle(options)
            for i, j, u, v in options:
                cells = {(x, y) for x in range(i, i + u) for y in range(j, j + v)}
                if not cells.isdisjoint(used) or rng.random() < 0.15:
                    continue
                used.update(cells)
                boxes.append((i, j, u, v))
            yield w, h, a, b, boxes, None


if __name__ == "__main__":
    stats = Counter()
    for *args, q in examples():
        check(*args, stats, q)
    print(dict(stats))
    print("PASS")
