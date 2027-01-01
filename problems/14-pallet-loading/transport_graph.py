"""Exact planar transport graph, empty-face removal and arc extraction.

Coordinates in the drawn graph use four units per physical unit.
All physical tiles are given by x,y,width,height.
"""

from collections import Counter, defaultdict, deque
from fractions import Fraction as F
from functools import cmp_to_key
from itertools import product

stats = Counter()


def key(p, q):
    return (p, q) if p < q else (q, p)


def diff(p, q):
    return p[0] - q[0], p[1] - q[1]


def cross(a, b):
    return a[0] * b[1] - a[1] * b[0]


def det(p, q, r):
    return cross(diff(q, p), diff(r, p))


def adjacency(edges):
    g = defaultdict(list)
    for p, q in edges:
        g[p].append(q)
        g[q].append(p)
    return g


def directed(M, p, q):
    return M[p, q] if p < q else -M[q, p]


def sign(u):
    return int(u > 0) - int(u < 0)


def lattice(W, H, a, b, tiles, holes, d):
    assert d in (a, b)
    c = pow(a * b // d, -1, d)
    # The internal edge dictionaries are keyed in increasing endpoint order.
    table = [{} for _ in range(d)]
    special = {(4 * x + 2, 4 * y + 2) for x, y in holes}
    special.update([(-2, 2 * H), (4 * W + 2, 2 * H)])

    def put(x, p, q, m):
        assert p < q and (p, q) not in table[x % d]
        table[x % d][p, q] = m % d

    for x, y, w, h in tiles:
        l = 4 * x
        r = l + 4 * w
        m = 4 * y + 2 * h
        A = (l + 1, m)
        B = (r - 1, m)
        for j in range(y, y + h):
            put(x, (l, 4 * j + 2), A, c)
            put(x + w, B, (r, 4 * j + 2), c)
        if w == d:
            put(x, A, B, 1)
    for x, y in holes:
        p = (4 * x + 2, 4 * y + 2)
        put(x, (4 * x, 4 * y + 2), p, c)
        put(x + 1, p, (4 * x + 4, 4 * y + 2), c)
    for j in range(H):
        put(0, (-1, 2 * H), (0, 4 * j + 2), c)
        put(W, (4 * W, 4 * j + 2), (4 * W + 1, 2 * H), c)
    put(0, (-2, 2 * H), (-1, 2 * H), H * c)
    put(W, (4 * W + 1, 2 * H), (4 * W + 2, 2 * H), H * c)
    out = []
    for color, M in enumerate(table):
        g = adjacency(M)
        unseen = set(g)
        while unseen:
            root = min(unseen)
            unseen.remove(root)
            stack = [root]
            parts = {}
            while stack:
                p = stack.pop()
                assert p in special or sum(directed(M, p, q) for q in g[p]) % d == 0
                if p in special:
                    assert len(g[p]) == 1
                for q in g[p]:
                    k = key(p, q)
                    parts[k] = M[k]
                    if q in unseen:
                        unseen.remove(q)
                        stack.append(q)
            out.append((color, parts))
    stats["original segments"] += sum(len(E) for j, E in out)
    return special, out


def angle(p, a, b):
    a, b = diff(a, p), diff(b, p)
    left = lambda u: u[1] < 0 or (u[1] == 0 and u[0] < 0)
    if left(a) != left(b):
        return 1 if left(a) else -1
    return -sign(cross(a, b))


def faces(M):
    g = adjacency(M)
    for p in g:
        g[p].sort(key=cmp_to_key(lambda a, b, p=p: angle(p, a, b)))
    seen = set()
    for p in g:
        for q in g[p]:
            if (p, q) in seen:
                continue
            u, v = p, q
            walk = []
            while (u, v) not in seen:
                seen.add((u, v))
                walk.append((u, v))
                back = g[v]
                u, v = v, back[back.index(u) - 1]
            assert (u, v) == (p, q)
            if sum(cross(u, v) for u, v in walk) > 0:
                yield walk


def inside(walk, p):
    n = 0
    for u, v in walk:
        if u[1] <= p[1] < v[1] and det(u, v, p) > 0:
            n += 1
        if v[1] <= p[1] < u[1] and det(u, v, p) < 0:
            n -= 1
    return n != 0


def _enclosed(walk, points):
    """Limit winding tests to points inside the coordinate bounds."""
    X, Y = zip(*(u for u, v in walk))
    l, r = min(X), max(X)
    b, t = min(Y), max(Y)
    for p in points:
        if l <= p[0] <= r and b <= p[1] <= t and inside(walk, p):
            yield p


def _prune(M, special):
    neighbors = {p: set(q) for p, q in adjacency(M).items()}
    queue = deque(p for p in neighbors if p not in special and len(neighbors[p]) == 1)
    while queue:
        p = queue.popleft()
        if not neighbors[p]:
            continue
        q = neighbors[p].pop()
        assert not M[key(p, q)]
        del M[key(p, q)]
        neighbors[q].remove(p)
        if q not in special and len(neighbors[q]) == 1:
            queue.append(q)


def _open(M, d, regions, roots):
    """An exterior face and all protected faces seed the dual search.

    Each other face opens into its parent before its children are processed.
    Its original facial walk is intact: an earlier face only removed an edge
    shared with one of its own predecessors. Use the *current* shared weight.
    """
    left = {edge: i for i, walk in enumerate(regions) for edge in walk}
    children = defaultdict(list)
    for (p, q), i in left.items():
        j = left.get((q, p), -1)
        if i != j:
            children[j].append((i, p, q))
    seen = {-1, *roots}
    queue = deque([-1, *sorted(roots)])
    while queue:
        j = queue.popleft()
        for i, p, q in children[j]:
            if i in seen:
                continue
            seen.add(i)
            queue.append(i)
            edge = key(p, q)
            delta = -M[edge] if p < q else M[edge]
            for u, v in regions[i]:
                e = key(u, v)
                M[e] = (M[e] + (delta if u < v else -delta)) % d
            assert not M[edge]
            del M[edge]
            stats["opened faces"] += 1
    assert len(seen) == len(regions) + 1


def simplify(W, H, a, b, d, graph, special, eps):
    protected = {(x, y - eps) for x, y in special}
    marked = {(x, y - eps) for x, y in special if 0 < x < 4 * W}
    retained = []
    charged = Counter()
    hidden = 0
    for color, M in graph:
        regions = list(faces(M))
        nodes = adjacency(M)
        assert len(regions) == len(M) - len(nodes) + 1
        if not special.intersection(nodes):
            enclosed = {p for w in regions for p in _enclosed(w, marked)}
            if not enclosed:
                stats["discarded components"] += 1
                continue
            assert len(enclosed) >= d and len(enclosed) % d == 0
            charged.update(enclosed)
            hidden += 1
        retained.append((color, M.copy(), regions))
    assert max(charged.values(), default=0) <= H // (a * b)
    assert hidden * d <= len(marked) * (H // (a * b))
    stats["hidden components"] += hidden
    samples = []
    for _, M, _ in retained:
        p, q = next(iter(M))
        samples.append((F(p[0] + q[0], 2), F(p[1] + q[1], 2)))
    facecount = 0
    for i, (_, M, regions) in enumerate(retained):
        required = protected.union(p for k, p in enumerate(samples) if k != i)
        roots = {
            k
            for k, w in enumerate(regions)
            if next(_enclosed(w, required), None) is not None
        }
        _open(M, d, regions, roots)
        _prune(M, special)
        count = sum(1 for _ in faces(M))
        assert count == len(roots)
        facecount += count
    assert facecount <= len(retained) + len(special)
    stats["kept bounded faces"] += facecount
    return [(c, M) for c, M, _ in retained]


def chains(graph, d, special):
    out = []
    for color, M in graph:
        g = adjacency(M)
        todo = set(M)
        if not todo:
            continue
        branch = {p for p in g if len(g[p]) != 2 or p in special} or {min(g)}
        for p in sorted(branch):
            for q in sorted(g[p]):
                if key(p, q) not in todo:
                    continue
                x, y = p, q
                u = directed(M, p, q) % d
                path = [x]
                while True:
                    assert directed(M, x, y) % d == u
                    todo.remove(key(x, y))
                    path.append(y)
                    if y in branch:
                        break
                    x, y = y, next(z for z in g[y] if z != x)
                out.append((color, u, path))
        assert not todo
    stats["normal arcs"] += len(out)
    return out


def instance(W, H, a, b, tiles, d):
    """Given an explicit integral tiling, return original and simplified
    components, arcs, vacant unit cells, terminals, N and the box radius.
    Rectangles are (left, bottom, width, height). Use one of the two
    coprime tile sides as the modulus d.
    """
    occupied = set()
    for x, y, w, h in tiles:
        assert (
            (w, h) in ((a, b), (b, a)) and 0 <= x < x + w <= W and 0 <= y < y + h <= H
        )
        S = set(product(range(x, x + w), range(y, y + h)))
        assert occupied.isdisjoint(S)
        occupied.update(S)
    holes = set(product(range(W), range(H))) - occupied
    N = 10 + W * H + W + H + a + b
    eps = F(1, 100 * N**4)
    special, old = lattice(W, H, a, b, tiles, holes, d)
    clean = simplify(W, H, a, b, d, old, special, eps)
    arcs = chains(clean, d, special)
    assert len(arcs) <= 10 * (len(special) + H // (a * b) * len(holes) // d)
    return old, clean, arcs, holes, special, N, eps
