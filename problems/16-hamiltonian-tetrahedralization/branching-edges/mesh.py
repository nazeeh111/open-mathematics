"""Replay each insertion of the manuscript at fixed integer coordinates."""
from itertools import combinations
from collections import Counter, defaultdict
from coordinates import (example, OUTER, INSIDE, SPOKES, SPLITS, STEPS,
                         corners, slots)
from paths import key, paths, lift

ORIGIN = (0, 0, 0)


def minus(p, q):
    return p[0]-q[0], p[1]-q[1], p[2]-q[2]


def cross(p, q):
    return (p[1]*q[2]-p[2]*q[1], p[2]*q[0]-p[0]*q[2],
            p[0]*q[1]-p[1]*q[0])


def dot(p, q):
    return p[0]*q[0]+p[1]*q[1]+p[2]*q[2]


def plane(P, s):
    x, y, z = (P[i] for i in s)
    n = cross(minus(y, x), minus(z, x))
    offset = dot(n, x)
    return lambda p: dot(n, p)-offset


def shell(cells):
    cnt = Counter(f for c in cells for f in combinations(c, 3))
    assert cnt and max(cnt.values()) <= 2
    return {f for f, n in cnt.items() if n == 1}


def path(cells, cycle=False):
    assert cells and len(set(cells)) == len(cells)
    assert all(len(c) == len(set(c)) == 4 for c in cells)
    assert all(len(set(u) & set(v)) == 3
               for u, v in zip(cells, cells[1:]+cells[:int(cycle)]))


def flip(P, source, target):
    """Read one local circuit via the signed cofactors of its five points."""
    assert {len(source), len(target)} == {2, 3}
    V = key(set().union(*source))
    assert len(V) == 5
    signs = {}
    for i in range(5):
        c = V[:i]+V[i+1:]
        d = (-1)**i * plane(P, c[:3])(P[c[3]])
        assert d, (V, i)
        signs[c] = d
    a = {c for c, d in signs.items() if d > 0}
    b = {c for c, d in signs.items() if d < 0}
    assert (a == source and b == target) or (b == source and a == target)
    assert shell(a) == shell(b)
    assert sum(signs.values()) == 0


def changes(P, old, new):
    """The differences are disjoint local two-three or three-two moves."""
    A, B = old-new, new-old
    counts = Counter()
    while A:
        c = min(A)
        valid = False
        for d in sorted(A-{c}):
            V = set(c) | set(d)
            if len(V) != 5:
                continue
            parts = set(combinations(key(V), 4))
            a, b = A & parts, B & parts
            if a | b != parts:
                continue
            flip(P, a, b)
            counts[len(a), len(b)] += 1
            A -= a
            B -= b
            valid = True
            break
        assert valid, (c, A, B)
    assert not B
    return counts


def guards(P, records):
    for h, F in records.items():
        for i, old in enumerate(h):
            q = (F[SPOKES[i]], F[INSIDE[i-1]], F[INSIDE[i]])
            f = plane(P, q)
            ref = f(P[old])
            assert ref
            for j in range(len(P)):
                if j != old and j not in q:
                    assert (1 if ref > 0 else -1)*f(P[j]) < 0, (old, q, j, h)


VISIBLE = (
    'abc acd', 'abp', 'bcp', 'adp aip bip', 'adA', 'bAp biA bjp cjp',
    'cBp cjB cdp', 'cdC', 'dAp dlA dCp dkC', 'ABp ABi', 'BCp BCj',
    'CDp CDk', 'ADp ADl',
)


def recursive_sides(P, h, records, inherited=()):
    """The eight future cells and their descendants stay across old planes."""
    F = records[h]
    for outside in inherited:
        assert all(outside(P[F[x]]) > 0 for x in STEPS)
    tests = []
    for a in (1, 3):
        f = plane(P, (h[0], h[2], h[a]))
        s = 1 if f(ORIGIN) < 0 else -1
        tests.append(lambda p, g=f, d=s: d*g(p))
    for t in range(4):
        side = tests[int(t >= 2)]
        sites = ['p', INSIDE[t], SPLITS[t]]+[SPOKES[k] for k in corners(t)]
        assert all(side(P[F[u]]) > 0 for u in sites)
        for q in slots(F)[2*t:2*t+2]:
            if q in records:
                recursive_sides(P, q, records, inherited+(side,))
    outside = [c for c in lift(F, paths()[-1])
               if any(all(g(P[v]) >= 0 for v in c) for g in tests)]
    assert len(outside) >= 18


class Boundary:
    """The origin is strictly inside both examples and every later hull."""

    def __init__(self, P, sites, faces, flat):
        self.P, self.sites, self.flat = P, set(sites), flat
        self.support = {}
        for f in faces:
            self.record(f)

    def record(self, face):
        assert face not in self.support
        test = plane(self.P, face)
        sign = 1 if test(ORIGIN) < 0 else -1
        assert sign*test(ORIGIN) < 0
        square = self.flat and set(face) <= {1, 2, 3, 4}
        for j in self.sites-set(face):
            d = sign*test(self.P[j])
            if square and j in {1, 2, 3, 4}:
                assert d == 0
            else:
                assert d < 0, (face, j)
        self.support[face] = lambda x: sign*test(x)

    def add(self, v):
        assert v not in self.sites
        D = {f: g(self.P[v]) for f, g in self.support.items()}
        assert all(D.values()), v
        visible = {f for f, d in D.items() if d > 0}
        assert visible
        cnt = Counter(e for f in visible for e in combinations(f, 2))
        for f in visible:
            del self.support[f]
        self.sites.add(v)
        for e, n in cnt.items():
            if n == 1:
                self.record(key((*e, v)))
        assert len(self.support) == 2*len(self.sites)-4
        return visible

    def graph(self):
        G = defaultdict(set)
        for f in self.support:
            for a, b in combinations(f, 2):
                G[a].add(b)
                G[b].add(a)
        assert set(G) == self.sites
        if not self.flat:
            for v in G:
                for u, w in combinations(G[v], 2):
                    if w in G[u]:
                        assert key((v, u, w)) in self.support
            assert min(map(len, G.values())) >= 4
            assert max(map(len, G.values())) <= 32
        return G


def run(depth, flat=False):
    P, initial, records = example(depth, flat)
    guards(P, records)
    for h in initial:
        recursive_sides(P, h, records)
    if flat:
        cells = [(0, 1, 3, 4), (0, 1, 2, 3)]
    else:
        cells = list(map(key, initial))
    path(cells, not flat)
    B = Boundary(P, set().union(*cells), shell(cells), flat)
    pending = initial[::-1]
    seq = paths()
    flips = Counter()
    history = [set(cells)]
    losses = []
    while pending:
        h = pending.pop()
        F = records[h]
        beg = cells.index(key(h))
        rev = F['a'] not in cells[beg-1]
        prev = [key(h)]
        for letter, words, seen in zip(STEPS, seq[1:], VISIBLE):
            chunk = lift(F, words)
            assert set(h[i] for i in (0, 1, 3)) <= set(chunk[0])
            assert set(h[i] for i in (1, 2, 3)) <= set(chunk[-1])
            if rev:
                chunk.reverse()
            v = F[letter]
            vis = B.add(v)
            assert vis == set(lift(F, seen.split()))
            assert vis <= shell(prev), (h, letter, vis)
            placed = set(prev) | {key((*f, v)) for f in vis}
            moves = changes(P, placed, set(chunk))
            flips.update(moves)
            assert cells[beg:beg+len(prev)] == prev
            cells[beg:beg+len(prev)] = chunk
            path(cells, not flat)
            loss = len(set(prev)-set(chunk))
            assert loss <= 2
            losses.append(loss)
            prev = chunk
            history.append(set(cells))
            if depth == 1:
                assert shell(cells) == set(B.support)
        pending.extend(q for q in reversed(slots(F)) if q in records)
        for q in slots(F):
            assert key(q) in cells
            for t in (1, 3):
                assert key(q[i] for i in (0, 2, t)) in B.support

    assert len(B.sites) == len(P) and shell(cells) == set(B.support)
    G = B.graph()
    expected = (2 if flat else 4) + 23*len(records)
    assert len(cells) == expected
    b, s = 0, 0
    for old in history:
        b = max(b, len(old-set(cells)))
        s = max(s, sum(c not in old and (i == 0 or cells[i-1] in old)
                       for i, c in enumerate(cells)))
    print('depth', depth, 'flat', flat, 'vertices', len(P), 'cells', len(cells),
          'guards', 4*len(records), 'step loss', max(losses), 'b', b, 's', s,
          'maximum degree', max(map(len, G.values())) if not flat else '-',
          'moves', dict(flips))
    return P, cells


if __name__ == '__main__':
    import argparse
    if not __debug__:
        raise RuntimeError('Run with Python assertions enabled')
    parser = argparse.ArgumentParser()
    parser.add_argument('--deep', action='store_true', help='also check all 474 sites at depth two')
    args = parser.parse_args()
    run(1)
    run(1, True)
    if args.deep:
        run(2)
