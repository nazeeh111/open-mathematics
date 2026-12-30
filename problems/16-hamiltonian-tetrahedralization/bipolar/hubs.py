"""A bounded-degree sequence with a local obstruction at each hub."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from orders import Disk, area, edge, sides, solve
from geometry import supports, verify_space
from check_orders import mono, connected

PATTERNS = ('010101010001111110110', '010101010011111100110')


def rotate(a, i):
    x, y = a
    return ((x, y), (-y, x), (-x, -y), (y, -x))[i % 4]


def boundary(q):
    return [edge(a, b) for a, b in zip(q, q[1:]+q[:1])]


def local_paths(T, col):
    ports = {}
    N = defaultdict(list)
    for i, t in enumerate(T):
        assert len({col[v] for v in t}) == 2
        for a, b in sides(t):
            if col[a] != col[b]:
                N[a, b].append(i)
            if b < 4:
                ports[(a if b-a == 1 else 3)] = i
    adj = defaultdict(set)
    for visits in N.values():
        if len(visits) == 2:
            a, b = visits
            adj[a].add(b)
            adj[b].add(a)
    paths, used = [], set()
    for key, v in sorted(ports.items()):
        if v in used:
            continue
        path = [v]
        while True:
            used.add(v)
            rest = adj[v] - used
            if not rest:
                break
            v, = rest
            path.append(v)
        last, = [q for q, r in ports.items() if r == v]
        paths.append((key, last, path))
    assert len(used) == len(T)
    return paths


def patch():
    P = [rotate((4, -4), i) for i in range(4)] + [(0, 0)]
    P.extend(rotate((1, -1), i) for i in range(4))
    P.extend(rotate((Q(3, 2), 0), i) for i in range(4))
    H = [-100]*4 + [0] + [-1]*4 + [Q(-3, 2)]*4
    T = []
    for i in range(4):
        j = (i+1) % 4
        T.extend([(i, i+5, i+9), (i, i+9, j), (j, i+9, j+5)])
    for i in range(4):
        path = [i+5, 13+2*i, 14+2*i, ((i+1) % 4)+5]
        for t in (Q(1, 3), Q(2, 3)):
            g = 1-t*t
            x = 1-g/4
            P.append(rotate((x, t), i))
            H.append(-x+g/100)
        for u in (4, i+9):
            T.extend((u, a, b) for a, b in zip(path, path[1:]))
    assert len(T) == 36
    supports(P, H, T)
    for p, target in zip(PATTERNS, (1, 3)):
        assert local_paths(T, p)[0][1] == target
    return P, H, T


def band(k):
    assert k >= 1
    sites, offsets, triangles = patch()
    P = [(5, 0), (-3, 5), (-4, -4)]
    H = [-100]*3
    rings = []
    for i in range(k+1):
        r = Q(1, 2**i)
        rings.append(list(range(len(P), len(P)+4)))
        for t in range(4):
            P.append(rotate((r, -r), t))
            H.append(-r*r)
    o = len(P)
    P.append((0, 0))
    H.append(0)
    shell = [(0, 1, 2), (3, 4, 0), (4, 5, 1), (5, 6, 2), (6, 3, 2),
             (0, 1, 4), (1, 2, 5), (2, 0, 3)]
    T = shell[:] + [(o, a, b) for a, b in boundary(rings[-1])]
    macro = shell[:] + [tuple(rings[-1])]
    ids = []
    for i in range(k):
        r = Q(1, 2**i)
        for t in range(4):
            a, b = rings[i][t], rings[i][(t+1) % 4]
            d, c = rings[i+1][t], rings[i+1][(t+1) % 4]
            macro.append((a, b, c, d))
            group = [a, b, c, d]
            for j, ((x, y), h) in enumerate(zip(sites, offsets)):
                den = 3-Q(x, 4)
                s = 2*r/den
                vertex = rotate((s, Q(y, 4)*s), t)
                outer = -(r+r/2)*s+r*r/2
                w = outer+Q(h+100, den*2**(2*k+20))
                if j < 4:
                    assert P[group[j]] == vertex and H[group[j]] == w
                else:
                    group.append(len(P))
                    P.append(vertex)
                    H.append(w)
            ids.append(group)
            T.extend(tuple(group[v] for v in tri) for tri in triangles)
    assert len(P) == 72*k+8
    disk = Disk(P, T[0], T)
    assert disk.four_connected()
    assert min(map(len, disk.N)) >= 4
    assert max(map(len, disk.N)) <= 16
    for group in ids:
        hub = group[4]
        wedges = [(group[13+2*j], group[14+2*j]) for j in range(4)]
        for a, b in wedges:
            t = (hub, a, b)
            assert t in T and set(sides(t)).isdisjoint(disk.free)
        for choice in product(*wedges):
            assert all(area(P, hub, u, v) > 0
                       for u, v in zip(choice, choice[1:]+choice[:1]))
    supports(P, H, T[1:])
    bits = verify_space(P, H, T)
    return disk, bits, macro, rings, o, ids


def solve_band(disk, macro, rings, o, ids, corner):
    R = {i: int(i == corner) for i in range(3)}
    a, b = sorted(set(range(3)) - {corner})
    tip = next(t[2] for t in macro[5:8] if edge(a, b) == edge(*t[:2]))
    for i, square in enumerate(rings):
        for j, w in enumerate(square):
            R[w] = int((j+i+tip-3) % 2 == 0)
    assert R[tip] == 1
    ports, by = {}, defaultdict(set)
    for i, face in enumerate(macro):
        L = [e for e in boundary(face) if R[e[0]] != R[e[1]]]
        assert len(L) == (2 if len(face) == 3 else 4)
        ports[i] = L
        for e in L:
            by[e].add(i)
    assert all(len(n) == 2 for n in by.values())

    def labels(selector):
        parent = {e: e for e in by}
        def root(u):
            while parent[u] != u:
                u = parent[u]
            return u
        for i, L in ports.items():
            s = selector.get(i, 0)
            for z in range(0, len(L), 2):
                parent[root(L[z+s])] = root(L[(z+1+s) % len(L)])
        return {e: root(e) for e in by}

    state = {}
    while True:
        component = labels(state)
        count = len(set(component.values()))
        if count == 1:
            break
        j = next(i for i, L in ports.items() if len({component[e] for e in L}) == 2)
        state[j] = 1-state.get(j, 0)
        assert len(set(labels(state).values())) == count-1
    # At a square with boundary 0,1,0,1, center 0 joins ports 0 and 1.
    R[o] = R[rings[-1][0]] ^ state.get(8, 0)
    for j, S in enumerate(ids):
        word = PATTERNS[state.get(j+9, 0)]
        for u, w in zip(S, map(int, word)):
            if u in R:
                assert R[u] == w ^ R[S[0]]
            else:
                R[u] = w ^ R[S[0]]
    red = {i for i, v in R.items() if v == 0}
    assert all(not mono(t, red) for t in disk.T)
    assert connected(disk, red, disk.E)
    green = defaultdict(set)
    for (i, j), (m, n) in disk.inc.items():
        if R[i] != R[j]:
            green[m].add(n)
            green[n].add(m)
    assert all(len(green[i]) == 2 for i in range(len(disk.T)))
    seq = [0, min(green[0])]
    while True:
        v, = green[seq[-1]] - {seq[-2]}
        if not v:
            break
        seq.append(v)
        assert len(seq) <= len(disk.T)
    assert len(set(seq)) == len(seq) == len(disk.T)
    assert set(disk.T[seq[1]]) & set(disk.T[seq[-1]]) & set(disk.T[0]) == {corner}
    def bfs(x):
        out, seen = [x], {x}
        for u in out:
            for v in sorted(disk.N[u]):
                if R[u] == R[v] and v not in seen:
                    seen.add(v)
                    out.append(v)
        return out
    order = bfs(a) + bfs(corner)[::-1]
    d = Disk(disk.P, (a, corner, b), disk.T)
    rank = d.order(order)
    assert rank is not None and order[1] == b
    assert solve(d.n, d.core(rank, d.E)) == red
    return len(seq)-1


if __name__ == '__main__':
    for k in (1, 2, 3, 5):
        d, bits, macro, rings, o, ids = band(k)
        lengths = [solve_band(d, macro, rings, o, ids, j) for j in range(3)]
        print('bands', k, 'sites', d.n, 'bits', bits, 'degree', max(map(len, d.N)),
              'lengths', lengths, 'disjoint hubs', len(ids), flush=True)
