"""A second mesh and path test for the central-edge pairing, using coordinates only."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, permutations
from pathlib import Path

if not __debug__:
    raise RuntimeError('Run with assertions enabled.')

V = tuple(range(8))
Q = tuple(combinations(V, 4))
T = tuple(combinations(V, 3))
E = tuple(combinations(V, 2))


def det(P, t):
    a, b, c, d = (P[i] for i in t)
    x, y, z = (tuple(u-v for u, v in zip(q, a)) for q in (b, c, d))
    i, j, k = x
    l, m, n = y
    p, q, r = z
    return i*(m*r-n*q) - j*(l*r-n*p) + k*(l*q-m*p)


def hull(P):
    faces = []
    for f in T:
        values = [det(P, f+(x,)) for x in V if x not in f]
        if max(values) < 0 or min(values) > 0:
            faces.append(f)
    return faces


def standard(P):
    # Put the four degree-six vertices first, each followed four places
    # later by its unique nonneighbor among the four degree-three sites.
    H = hull(P)
    degrees = Counter(x for t in H for x in t)
    if sorted(degrees.values()) != [3]*4 + [6]*4:
        return None
    inner = [x for x in V if degrees[x] == 6]
    tips = []
    for v in inner:
        t, = [x for x in V if degrees[x] == 3 and not any(x in f and v in f for f in H)]
        tips.append(t)
    assert len(set(tips)) == 4
    return tuple(P[x] for x in inner+tips)


def arcs(P):
    H = det(P, range(4))
    return {(i,j) for i,j in permutations(range(4), 2)
            if H*det(P, tuple(i if t == j else 4+t for t in range(4))) > 0}


def masks(x):
    while x:
        v = (x & -x).bit_length()-1
        yield v
        x ^= 1 << v


def maximal(adj):
    # Maximal cliques, with a pivot selected from the union of the
    # possible and already explored vertices (Bron--Kerbosch).
    def visit(done, keep, seen):
        if not keep:
            if not seen:
                yield tuple(masks(done))
            return
        pivot = max(masks(keep | seen), key=lambda i: (adj[i] & keep).bit_count())
        for j in masks(keep & ~adj[pivot]):
            yield from visit(done | 1 << j, keep & adj[j], seen & adj[j])
            keep ^= 1 << j
            seen |= 1 << j
    yield from visit(0, (1 << len(adj))-1, 0)


def meshes(P, faces):
    # Independent geometric conflict test. Segment uv pierces open abc
    # iff they meet strictly and the three edge signs around uv agree.
    W = {t: abs(det(P, t)) for t in Q}
    assert all(W.values())
    total = sum(W[tuple(sorted(f+(0,)))] for f in faces if 0 not in f)
    owners = {r: sum(1 << i for i,t in enumerate(Q) if set(r) <= set(t)) for r in E+T}
    adj = [((1 << len(Q))-1) ^ (1 << i) for i in range(len(Q))]
    for a, b, c in T:
        for u, v in combinations([w for w in V if w not in (a,b,c)], 2):
            if det(P, (a,b,c,u))*det(P, (a,b,c,v)) > 0:
                continue
            d = [det(P, (u,v,x,y)) > 0 for x,y in ((a,b),(b,c),(c,a))]
            if len(set(d)) == 1:
                X, Y = owners[a,b,c], owners[u,v]
                for i in masks(X):
                    adj[i] &= ~Y
                for i in masks(Y):
                    adj[i] &= ~X
    for clique in maximal(adj):
        cells = [Q[i] for i in clique]
        if sum(W[t] for t in cells) != total:
            continue
        triangles = Counter(f for t in cells for f in combinations(t,3))
        assert set(triangles.values()) <= {1,2}
        assert {f for f,n in triangles.items() if n == 1} == set(faces)
        yield cells


def count_paths(cells, faces):
    # For each exterior node choose either one owner or both distinct
    # owners. The resulting graph must be a union of paths. Concatenate
    # the forced paths only across ordinary tetrahedral adjacencies.
    m = len(cells)
    ordinary = {tuple(sorted((i,j))) for i,j in combinations(range(m), 2)
                if len(set(cells[i]) & set(cells[j])) == 3}
    owner = defaultdict(list)
    for f in faces:
        edge = tuple(v for v in f if v < 4)
        assert len(edge) == 2
        i, = [i for i,t in enumerate(cells) if set(f) <= set(t)]
        owner[edge].append(i)
    assert len(owner) == 6
    prescribed = [owner[e] for e in sorted(owner)]
    forced = [[] for _ in range(m+6)]

    def completions():
        seen = set()
        parts = []
        for s, neighbors in enumerate(forced):
            if s in seen or len(neighbors) > 1:
                continue
            here, prev = s, -1
            while True:
                seen.add(here)
                tails = [v for v in forced[here] if v != prev]
                if not tails:
                    break
                dest, = tails
                prev, here = here, dest
            parts.append([(s,here)] if s == here else [(s,here), (here,s)])
        if len(seen) < m+6:
            return 0  # A forced cycle.
        @lru_cache(None)
        def extend(left, prev):
            if not left:
                return 1
            if prev >= m:
                return 0
            return sum(extend(left ^ 1 << i, y) for i in masks(left) for x,y in parts[i]
                       if prev < 0 or tuple(sorted((x,prev))) in ordinary)
        return extend((1 << len(parts))-1, -1)

    def choose(i, ends):
        if ends > 2:
            return 0
        if i == 6:
            return completions()
        u, v = prescribed[i]
        choices = [(u,)] if u == v else [(u,), (v,), (u,v)]
        nr = 0
        for row in choices:
            if any(len(forced[q]) >= 2 for q in row):
                continue
            for q in row:
                forced[m+i].append(q)
                forced[q].append(m+i)
            nr += choose(i+1, ends + (len(row) == 1))
            for q in row:
                forced[q].pop()
                forced[m+i].pop()
        return nr
    answer = choose(0, 0)
    assert answer % 2 == 0
    return answer//2


def main():
    directory = Path(__file__).resolve().parent
    counts = Counter()
    nmeshes = 0
    successful = []
    for line in (directory/'points.txt').read_text().splitlines():
        n, *coords = map(int, line.split())
        if n != 8:
            continue
        P = standard(tuple(zip(*[iter(coords)]*3)))
        if P is None:
            continue
        H = hull(P)
        A = arcs(P)
        assert all(sum(i == a for a,b in A) <= 1 and sum(i == b for a,b in A) <= 1
                   for i in range(4))
        cycle = any(all(pair in A for pair in zip(o,o[1:]+o[:1]))
                    for o in permutations(range(4)))
        counts[len(A),cycle] += 1
        good = []
        nr = 0
        for cells in meshes(P, H):
            nr += 1
            ways = count_paths(cells,H)
            if ways:
                good.append((len(cells), ways))
        nmeshes += nr
        assert nr > 0
        assert bool(good) == cycle
        if good:
            successful.append((nr,good))
    assert sum(counts.values()) == 36
    assert nmeshes == 4752
    assert len(successful) == 1
    print('stacked types by (off-diagonal arcs, four-cycle):', sorted(counts.items()))
    print('stacked types=36, meshes=', nmeshes)
    print('positive type (meshes, [(cells, paths modulo reversal)]):', successful)


if __name__ == '__main__':
    main()
