"""Exact checks of the projected polygons and opposite-face passages."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import combinations
from math import comb, gcd, lcm, prod

X, Y = 0, 1


def key(*a):
    return tuple(sorted(a))


def sides(p):
    return [key(i, j) for i, j in zip(p[-1:]+p[:-1], p)]


def integral(row):
    scale = lcm(*(q.denominator for q in row))
    a = tuple(int(q * scale) for q in row)
    d = gcd(*a)
    return tuple(z//d for z in a)


def det(rows):
    # Negative of the homogeneous determinant. This convention gives
    # a positive sign on (X,Y,a,b) for successive rim labels a,b.
    a, b, c, d = rows
    def minors(u, v):
        return tuple(u[i]*v[j]-u[j]*v[i] for i,j in combinations(range(4), 2))
    p, q, r, s, t, u = minors(a, b)
    A, B, C, D, E, F = minors(c, d)
    return -p*F + q*E - r*D - s*C + t*B - u*A


def example(k, extra):
    """The integer rows represent affine points (u,v,h)/(h+g)."""
    assert k >= 1 and 0 <= extra <= 2
    m = 3*k + 3 + extra
    M = 1000*m
    gap = Q(1, M)
    grid = (12*M)**(k+3)
    H = 10*m
    series = [(0, H)]
    for i in range(1, extra+3):
        t = Q(2*i, extra+2)
        series.append((t, 2-(2-t)**2/4))
    height = 2
    for j in range(1, k+1):
        delta = gap**j
        series += [(3*j, height + delta), (3*j + gap, 1)]
        height += 4*delta
        if j < k:
            series.append((3*j+2, height))
    rows = [(1, t, h, 1+t*t) for t, h in series]
    rows.append((-1, -(3*k-1+gap), 1, 1))
    assert len(rows) == m
    assert all(grid % z.denominator == 0 for p in rows for z in p)
    original = [(0, 0, 0, 1), (0, 0, 1, 0)] + list(map(integral, rows))
    # Avoid each forbidden height in the finite grid of the article.
    final = original[:2]
    for u, v, h, g in rows:
        for t in range(1, comb(m+2, 3)+2):
            p = integral((u, v, h+Q(t, grid**6), g))
            if all(det(q+(p,)) for q in combinations(final, 3)):
                final.append(p)
                break
        else:
            raise AssertionError("grid exhausted")
    for t in combinations(range(m+2), 4):
        d, e = (det(tuple(r[i] for i in t)) for r in (original, final))
        assert e and d*e >= 0
    return final


class Star:
    def __init__(self, rows):
        self.p = rows
        self.V = tuple(range(len(rows)))
        self.rim = self.V[2:]
        self.initial = {key(X,Y,*e) for e in sides(self.rim)}
        self.values = {q: det(tuple(rows[i] for i in q))
                       for q in combinations(self.V, 4)}
        self.weight = {q: Q(abs(d), prod(sum(rows[i][2:]) for i in q))
                       for q, d in self.values.items()}
        assert all(sum(p[2:]) > 0 for p in self.p)

    def sign(self, *q):
        if len(set(q)) != 4:
            return 0
        d = self.values[key(*q)]
        inv = sum(i > j for i,j in combinations(q, 2))
        return ((d > 0)-(d < 0))*(-1)**inv

    def hull(self):
        # This check uses the general position of the family.
        assert all(self.values.values())
        R = self.rim
        for a, b in zip(R[-1:]+R[:-1], R):
            assert self.sign(X,Y,a,b) > 0
            assert all(self.sign(Y,a,b,i) < 0 for i in self.V if i not in (Y,a,b))
        assert all(r[2] > 0 and r[3] > 0 for r in self.p[2:])
        assert all(self.sign(Y,*q) < 0 for q in combinations(R, 3))

    def sections(self):
        R = self.rim
        n = len(R)
        ok = {t for t in combinations(R, 3)
              if self.sign(X,*t) > 0 and self.sign(Y,*t) < 0}

        @cache
        def count(i, length):
            if length == 1:
                return 1
            j = (i+length) % n
            total = 0
            for r in range(1, length):
                u = (i+r) % n
                if key(R[i], R[u], R[j]) in ok:
                    total += count(i, r)*count(u, length-r)
            return total

        number = count(0, n-1)
        if not number:
            return 0, [], set()
        cuts = set()
        for i, j in combinations(range(n), 2):
            h = j-i
            if 1 < h < n-1 and count(i, h)*count(j, n-h) == number:
                cuts.add((R[i], R[j]))

        def split(H):
            for i, j in combinations(range(len(H)), 2):
                if 1 < j-i < len(H)-1 and (H[i],H[j]) in cuts:
                    return split(H[i:j+1]) + split(H[:i+1]+H[j:])
            return [H]

        return number, split(R), cuts

    def faces(self, t):
        assert self.values[t]
        for j, i in enumerate(t):
            f = t[:j]+t[j+1:]
            yield f, self.sign(*f, i)

    def shell(self, mesh):
        assert len(mesh) == len(set(mesh))
        d = defaultdict(list)
        for t in mesh:
            for f, s in self.faces(t):
                d[f].append(s)
        assert all(len(L)==1 or sorted(L)==[-1,1] for L in d.values())
        return {f:L[0] for f,L in d.items() if len(L)==1}

    def volume(self, mesh):
        return sum(self.weight[t] for t in mesh)

    def exchange(self, mesh, source, target):
        assert source <= mesh and not (target & mesh)
        assert self.shell(source) == self.shell(target)
        assert self.volume(source) == self.volume(target)
        assert sorted((len(source),len(target))) == [2,3]
        points = set().union(*map(set, source))
        assert len(points) == 5
        assert set(combinations(sorted(points), 4)) == source | target
        # Both sides are exactly the alternating-minor parts of a circuit.
        a = tuple(sorted(points))
        positive = {t for i in range(5) if
                    (-1)**i*self.sign(*(t:=a[:i]+a[i+1:])) > 0}
        assert positive in (source, target)
        mesh.difference_update(source)
        mesh.update(target)

    def common_cones(self, triangles):
        mesh = self.initial.copy()
        pending = triangles.copy()
        moves = 0
        while len(pending)>1:
            for abc in sorted(pending):
                around = {key(X,Y,*e) for e in combinations(abc,2)}
                pair = around & mesh
                if len(pair)!=2:
                    continue
                (edge,) = around - mesh
                i, j = edge[2:]
                b = next(a for a in abc if a not in edge)
                # Positive cone of i,j contains b in the normal diagram.
                if self.sign(X,Y,i,b)*self.sign(X,Y,b,j) <= 0:
                    continue
                if self.sign(X,Y,i,b) != self.sign(X,Y,i,j):
                    continue
                self.exchange(mesh, pair, {edge,(X,)+abc,(Y,)+abc})
                pending.remove(abc)
                moves += 1
                break
            else:
                raise AssertionError("no removable ear")
        (last,) = pending
        self.exchange(mesh, {key(X,Y,*e) for e in sides(last)},
                      {(X,)+last, (Y,)+last})
        assert mesh == {(p,)+t for t in triangles for p in (X,Y)}
        return mesh, moves+1

    def construct(self, pieces):
        triangles = set()
        for q in pieces:
            assert len(q) in (3,4)
            triangles.add(q[:3])
            if len(q)==4:
                triangles.add((q[0],q[2],q[3]))
        mesh, flips = self.common_cones(triangles)
        for q in pieces:
            if len(q)==3:
                continue
            a,b,c,d = q
            assert self.values[q]
            for pole in (X,Y):
                before = {key(pole,a,b,c), key(pole,a,c,d)}
                after = {q, key(pole,a,b,d), key(pole,b,c,d)}
                if self.volume(before)==self.volume(after):
                    self.exchange(mesh, before, after)
                    flips += 1
                    break
            else:
                raise AssertionError("quadrilateral did not switch")
        assert self.volume(mesh) == self.volume(self.initial)
        assert self.shell(mesh) == self.shell(self.initial)
        return mesh, flips


def routes(mesh, edge):
    """Count spanning orders directed from the x owner to the y owner."""
    M = tuple(sorted(mesh))
    (i,), (j,) = ([u for u,t in enumerate(M) if set((p,)+edge)<=set(t)]
                  for p in (X,Y))
    graph = [[u for u,q in enumerate(M) if len(set(t)&set(q))==3] for t in M]

    @cache
    def visit(u, pending):
        if u == j:
            return int(not pending)
        return sum(visit(v,pending ^ (1<<v))
                   for v in graph[u] if pending & (1<<v))

    return visit(i, ((1<<len(M))-1) ^ (1<<i))


def check(k, extra):
    s = Star(example(k, extra))
    s.hull()
    number, pieces, cuts = s.sections()
    root = (s.rim[0],s.rim[-1])
    m = len(s.rim)
    assert number == 2**k and len(cuts) == len(pieces)-1
    profile = Counter((len(H),len(set(sides(H)) & (cuts|{root}))) for H in pieces)
    assert profile == Counter({(4,3):k, (3,1):k+1, (3,2):extra})
    result, steps = s.construct(pieces)
    assert steps == m-2+k
    assert len(result) == 2*m-4+k
    assert sum(t[0] > Y for t in result)==k
    assert routes(result,root)==1
    return m, number, len(pieces), len(result), steps


if __name__ == "__main__":
    print("rim  common  pieces  cells  flips")
    for k in range(1,5):
        for extra in range(3):
            print(*check(k,extra), flush=True)
