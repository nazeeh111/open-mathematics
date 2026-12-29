"""Exact checks for a single insertion with prescribed exterior loss.

Python 3.10+, no third-party packages. By default check the shipped examples
and two larger ones. With --emit L R print a checked, standalone JSON instance.
"""
from argparse import ArgumentParser
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import comb, prod
from pathlib import Path
import json
import sys


def key(*x):
    return tuple(sorted(x))


def determinant(x, y, z, w):
    """Six complementary minors, using homogeneous representatives."""
    a, b, c, d = x
    e, f, g, h = y
    i, j, k, l = z
    m, n, o, p = w
    return ((a*f-b*e)*(k*p-l*o) - (a*g-c*e)*(j*p-l*n)
            + (a*h-d*e)*(j*o-k*n) + (b*g-c*f)*(i*p-l*m)
            - (b*h-d*f)*(i*o-k*m) + (c*h-d*g)*(i*n-j*m))


def scale(x):
    a, c, h, t = x
    return a+c+h-t


class Geometry:
    def __init__(self, points):
        self.p = points
        self.v = key(*points)
        self.s = {v: scale(points[v]) for v in points}
        assert min(self.s.values()) > 0
        self.vol = {u: determinant(*(points[z] for z in u))
                    for u in combinations(self.v, 4)}
        assert all(self.vol.values())

    def side(self, f, u):
        assert u not in f and f == key(*f)
        det = self.vol[key(*f, u)]
        return 1 if (det > 0) != (sum(z > u for z in f) % 2 == 1) else -1

    def crosses(self, edge, face):
        """Strict meeting in both relative interiors, via the circuit."""
        u = key(*edge, *face)
        if len(set(u)) < 5:
            return False
        v = [(-1)**i * self.vol[u[:i]+u[i+1:]] for i in range(5)]
        shore = {a for a, d in zip(u, v) if d > 0}
        return shore == set(edge) or shore == set(face)

    def measure(self, tet):
        return Fraction(abs(self.vol[tet]), prod(self.s[v] for v in tet))

    def hull(self, vertices):
        hull = {}
        for f in combinations(vertices, 3):
            signs = {self.side(f, v) for v in vertices if v not in f}
            if len(signs) == 1:
                hull[f] = signs.pop()
        assert len(hull) == 2*len(vertices)-4
        assert set().union(*hull) == set(vertices)
        return hull

    def boundary(self, cells):
        assert len(cells) == len(set(cells))
        owners = defaultdict(list)
        for t in cells:
            assert t in self.vol
            for v in t:
                f = key(*(set(t)-{v}))
                owners[f].append(self.side(f, v))
        assert all(len(v) == 1 or sorted(v) == [-1, 1] for v in owners.values())
        return {f: v[0] for f, v in owners.items() if len(v) == 1}

    def mesh(self, cells, hull, path=False):
        assert self.boundary(cells) == hull
        assert set().union(*cells) == set().union(*hull)
        q = min(set().union(*hull))
        assert sum(map(self.measure, cells)) == sum(
            self.measure(key(q, *f)) for f in hull if q not in f)
        edges = {e for t in cells for e in combinations(t, 2)}
        faces = {f for t in cells for f in combinations(t, 3)}
        assert not any(self.crosses(e, f) for e in edges for f in faces)
        if path:
            assert all(len(set(s) & set(t)) == 3
                       for s, t in zip(cells, cells[1:]))


def example(L, R):
    assert min(L, R) >= 1
    b = max(L, R)+3
    m = 6*b+2
    centers = list(range(3, m-2, 6))
    assert len(centers) == b
    a, c, p = 'a', 'c', 'p'
    r = [f'r{i}' for i in range(m+1)]
    d = r[m]
    pts = {a: (1, 0, 0, 0), c: (0, 1, 0, 0), p: (0, 0, -2, 1-2*m)}
    pts.update({v: (i*(3*m-i), i*i*(6*m-i), 1, i)
                for i, v in enumerate(r)})
    index = {r[i]: i for i in range(m)}
    M = 2**20*m**6

    def add(v, h, x, y, w, q, sign):
        N = M+len(index)-m
        pts[v] = tuple(N**3*u + N**2*t + sign*N*s - z
                       for u, t, s, z in zip(pts[x], pts[y], pts[w], pts[q]))
        index[v] = h

    top = [key(a, c, r[i], r[i+1]) for i in range(m)]
    bot = [key(c, d, r[i], r[i+1]) for i in range(m-1)]
    pair = {}
    for j in centers:
        z = f'z{j}'
        add(z, j, r[j], r[j+1], a, d, -1)
        pair[j] = [key(z, h, r[j], r[j+1]) for h in (a, d)]
    left, right = [], []
    for tag, h, u, chain in [('l', 0, r[1], left), ('s', m-1, a, right)]:
        q = c
        for i in range(1, (L if tag == 'l' else R)+1):
            v = f'{tag}{i}'
            add(v, h, r[h], d, u, q, 1)
            chain.append(key(r[h], d, u, v))
            q, u = u, v
    assert len(pts) == 7*b+6+L+R
    g = Geometry(pts)
    small = g.hull(tuple(v for v in g.v if v != p))
    big = g.hull(g.v)
    visible = {key(a, c, v) for v in (r[0], d)}
    assert small.keys() - big.keys() == visible
    assert big.keys() - small.keys() == {key(p, u, v)
                                        for u in (a, c) for v in (r[0], d)}
    assert {f for f in small if g.side(f, p) != small[f]} == visible
    assert {v for f in big if p in f for v in f if v != p} == {a, c, d, r[0]}

    old = list(reversed(left))
    for i in range(m-1):
        column = [top[i], *pair.get(i, []), bot[i]]
        old.extend(column if i % 2 else reversed(column))
    old.extend([top[-1], *right])
    assert len(old) == 14*b+3+L+R
    g.mesh(old, small, True)
    check_old(old, top, bot, pair, left, right)
    x, y = key(a, c, p, r[0]), key(a, c, p, d)
    placing = old + [x, y]
    g.mesh(placing, big)
    for side in [left, right]:
        for i, t in enumerate(side):
            f = key(*(set(t) & set(side[i-1] if i else
                                   bot[0] if side is left else top[-1])))
            assert len(f) == 3
            assert all(any(set(e) <= set(u) for u in big)
                       for e in combinations(f, 2))
            s = g.side(f, next(iter(set(t)-set(f))))
            tail = set().union(*side[i:])-set(f)
            assert tail == {v for v in g.v if v not in f and g.side(f, v) == s}

    # A sequence of strict 2-to-3 flips. Trace the route after each insertion.
    def restore(path, chain, owner):
        assert set(path+chain) == set(placing)
        assert all(len(set(u) & set(v)) == 3 for u, v in zip(path, path[1:]))
        flips = []
        for i, t in enumerate(chain):
            where, = [j for j, u in enumerate(path) if len(set(t) & set(u)) == 3]
            assert 0 < where < len(path)-1
            host = path[where]
            f = key(*(set(t) & set(host)))
            edge = key(*(set(t) ^ set(host)))
            assert g.crosses(edge, f)
            new = [key(*edge, *h) for h in combinations(f, 2)]
            first, = [v for v in new if len(set(v) & set(path[where-1])) == 3]
            last, = [v for v in new if len(set(v) & set(path[where+1])) == 3]
            mid, = set(new)-{first, last}
            assert g.boundary(new) == g.boundary([host, t])
            flips.append(dict(old=[host, t], new=[first, mid, last]))
            path[where:where+1] = [first, mid, last]
            g.mesh(path+chain[i+1:], big)
        g.mesh(path, big, True)
        assert set(old)-set(path) == set(chain) | {owner}
        assert len(path) == len(old)+len(chain)+2
        return dict(flips=flips, new_path=path)

    change_right = restore(old[:-R] + [y, x], right, top[-1])
    alternate = list(reversed(right))+[top[-1], y, x]
    for i in range(m-1):
        column = [top[i], *pair.get(i, []), bot[i]]
        alternate.extend(reversed(column) if i % 2 else column)
    change_left = restore(alternate, left, bot[0])
    assert set(top) <= set(change_left['new_path'])
    check_orders(g, m, r, index)
    check_windows(g, m, r, index, top, bot, pair)
    return dict(L=L, R=R, b=b, m=m, M=M, points=pts, old_path=old,
                placed=[x, y], right=change_right, left=change_left)


def check_old(old, top, bot, pair, left, right):
    """Count the old traversals directly, then check the width-two bags."""
    adj = {t: set() for t in old}
    for u, v in combinations(old, 2):
        if len(set(u) & set(v)) == 3:
            adj[u].add(v)
            adj[v].add(u)
    assert {t for t in adj if len(adj[t]) == 1} == {old[0], old[-1]}

    def count(start, rest):
        if start == old[-1]:
            return int(not rest)
        # An internal future cell needs two neighbors in the residual graph.
        choices = adj[start] & rest
        for v in rest:
            if v == old[-1]:
                continue
            n = len(adj[v] & rest)
            if not n:
                return 0
            if n == 1:
                choices &= {v}
        return sum(count(v, rest-{v}) for v in choices)

    assert count(old[0], set(old[1:])) == 1
    bags, edges = [], []

    def bag(prev, *cells):
        i = len(bags)
        if prev is not None:
            edges.append((prev, i))
        bags.append(set(cells))
        return i

    previous = None
    for i in range(len(bot)):
        previous = bag(previous, top[i], bot[i], top[i+1])
        if i in pair:
            u, v = pair[i]
            arm = bag(previous, top[i], bot[i], u)
            bag(arm, bot[i], u, v)
        if i+1 < len(bot):
            previous = bag(previous, bot[i], top[i+1], bot[i+1])
    for parent, u, chain in [(0, bot[0], left), (previous, top[-1], right)]:
        for v in chain:
            parent = bag(parent, u, v)
            u = v
    assert set().union(*bags) == set(old)
    assert max(map(len, bags)) == 3
    for u, neighbors in adj.items():
        occurrence = {i for i, b in enumerate(bags) if u in b}
        assert sum(i in occurrence and j in occurrence for i, j in edges) == len(occurrence)-1
        assert neighbors <= set().union(*(bags[i] for i in occurrence))


def check_orders(g, m, r, index):
    a, c, p, d = 'a', 'c', 'p', r[-1]
    for v, i in index.items():
        A, C, h, t = g.p[v]
        assert h > 0 and 0 <= 2*t < (2*m-1)*h
        for w, j in index.items():
            if j <= i:
                continue
            B, D, H, T = g.p[w]
            assert t*H < h*T
            assert (A-g.p[d][0]*h)*(m*H-T) < (B-g.p[d][0]*H)*(m*h-t)
            assert g.crosses((p, w), (a, c, v))
            for n in range(i+1, j):
                assert g.crosses((v, w), (c, r[n], d))

def check_windows(g, m, r, index, top, bot, pair):
    """Check the permitted neighborhoods independently by circuit exclusion."""
    a, c, p, d = 'a', 'c', 'p', r[-1]
    exclusions = []
    for j, bypass in pair.items():
        fixed = set(bot[j-2:j+3]+bypass)
        for group in exclusions:
            assert all(len(set(s) & set(t)) < 3 for s in group for t in fixed)
        exclusions.append(fixed)
        edges = {e for t in fixed for e in combinations(t, 2)}
        faces = {f for t in fixed for f in combinations(t, 3)}

        forbidden = {}

        def conflicted(t):
            if t not in forbidden:
                forbidden[t] = (
                    any(g.crosses(e, f) for e in combinations(t, 2) for f in faces)
                    or any(g.crosses(e, f) for f in combinations(t, 3) for e in edges))
            return forbidden[t]

        for i in range(j-1, j+3):
            u = r[i]
            # Every edge that skips this cut pierces a retained triangle.
            assert key(c, u, d) in faces
            assert all(g.crosses((v, w), (c, u, d))
                       for v in index for w in index if index[v] < i < index[w])
            # First discard edges at u pierced by the end triangles.
            near = []
            for v in g.v:
                if v == u:
                    continue
                if v in index and abs(index[v]-i) > 1:
                    t = i + (1 if index[v] > i else -1)
                    f = key(c, r[t], d)
                    assert f in faces and g.crosses((u, v), f)
                else:
                    near.append(v)
            expected = {key(a, c, p, u)}
            for n in (i-1, i):
                expected.add(top[n])
                expected.update(key(p, h, r[n], r[n+1]) for h in (a, c))
            observed = {t for t in (key(*v, u) for v in combinations(near, 3))
                        if t not in fixed and not conflicted(t)}
            assert observed == expected, (i, observed ^ expected)
            # The opposite vertex at acd cannot be earlier than this cut.
            for v, level in index.items():
                if level < i:
                    assert conflicted(key(a, c, d, v))
    assert len(exclusions) * 6 + 2 == m


def check_degrees():
    """Independent degree enumeration for all row choices at one column."""
    choices = list(product(range(2), repeat=3))
    odd = [h for h in choices if sum(h) % 2]
    middle = (0, 1, 0)
    for l, r, x, y, z in product(odd, odd, range(2), range(2), range(2)):
        if (l[0]+r[0]+x+z, l[1]+r[1]+x+y, l[2]+r[2]+y+z) != (2, 2, 2):
            continue
        assert (middle in (l, r)) == bool(z)
    for l, r, x in product((0, 1), repeat=3):
        if l+r+x+1 == 2:
            assert not (l and r)


def encoded(L, R):
    return (json.dumps(example(L, R), sort_keys=True, indent=2)+'\n').encode('ascii')


def main():
    if not __debug__:
        sys.exit('Remove -O and run with assertions enabled.')
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--emit', type=int, nargs=2, metavar=('L', 'R'))
    args = parser.parse_args()
    check_degrees()
    if args.emit is not None:
        if min(args.emit) < 1:
            parser.error('Both lengths must be positive')
        sys.stdout.buffer.write(encoded(*args.emit))
        return
    for L, R in [(1, 1), (1, 2), (2, 2), (3, 1), (1, 3), (3, 3)]:
        data = encoded(L, R)
        if (L, R) in [(1, 1), (3, 1)]:
            path = Path(__file__).with_name(f'chains-{L}-{R}.json')
            assert data == path.read_bytes()
        b = max(L, R)+3
        n, s = 7*b+6+L+R, 14*b+3+L+R
        print(f'L={L} R={R} vertices={n} determinants={comb(n, 4)} '
              f'blocks={b} old={s} left={s+2+L} right={s+2+R}')


if __name__ == '__main__':
    main()
