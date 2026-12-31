"""Exact sign oracle for the integer points, with no expanded large coordinates."""
from functools import lru_cache
from itertools import combinations

def key(*labels):
    return tuple(sorted(labels))


def sign(t):
    return (t > 0)-(t < 0)


def det3(a, b, c):
    return (a[0]*(b[1]*c[2]-b[2]*c[1]) +
            a[1]*(b[2]*c[0]-b[0]*c[2]) +
            a[2]*(b[0]*c[1]-b[1]*c[0]))


def det4(a, b, c, d):
    return (d[3]*det3(a,b,c)-c[3]*det3(a,b,d)
            + b[3]*det3(a,c,d)-a[3]*det3(b,c,d))


class Points:
    """Integer rows are stored as arithmetic expressions in earlier rows."""

    def __init__(self, m):
        self.m = m
        self.base = [(1,0,0,0), (0,1,0,0), (0,0,-2,1-2*m)]
        self.base.extend((t*(3*m-t), t*t*(6*m-t), 1, t) for t in range(m+1))
        self.a, self.c, self.p = 0, 1, 2
        self.r = list(range(3, m+4))
        self.d = self.r[-1]
        self.expr = {}
        self.twins = set()
        self.index = {x: j for j, x in enumerate(self.r[:-1])}
        self.raw_sign = lru_cache(maxsize=60000)(self._sign)

    def __len__(self):
        return len(self.base)+len(self.expr)

    def point(self, i, j, u, v):
        assert i in self.index and max(i, j, u, v) < len(self)
        assert len({i,j,u,v}) == 4
        x = len(self)
        self.expr[x] = (i,j,u,v)
        self.index[x] = self.index[i]
        return x

    def twin(self, z):
        """Use a point on the old az as leading term before a strict insertion."""
        x,y,u,v = self.expr[z]
        assert u == self.a and v == self.d and z == len(self)-1
        w = self.point(z,u,x,y)
        self.twins.add(w)
        return w

    def _sign(self, a, b, c, d):
        # The newest row has the largest label.
        if d < len(self.base):
            return sign(det4(self.base[a], self.base[b], self.base[c], self.base[d]))
        if d in self.twins:
            # The leading row is N*z + (N**2-1)*a. With z already in the
            # determinant only the second summand contributes. Otherwise use
            # N**4*x + N**3*y - N*d - a with x,y consecutive sites.
            z,u,x,y = self.expr[d]
            if z in (a,b,c):
                if u not in (a,b,c):
                    return self.orientation(a,b,c,u)
                for w in (x,y):
                    if w not in (a,b,c):
                        return -self.orientation(a,b,c,w)
                raise AssertionError('two sites in one remaining position')
            for w,direction in ((x,1),(y,1),(self.d,-1),(self.a,-1)):
                if w not in (a,b,c):
                    return direction*self.orientation(a,b,c,w)
            raise AssertionError('four distinct sites in a triple')

        for j, w in enumerate(self.expr[d]):
            if w == a or w == b or w == c:
                continue
            s = self.orientation(a,b,c,w)
            assert s
            return s if j < 2 else -s
        raise AssertionError('four labels inside a triple')

    def orientation(self, a,b,c,d):
        s = 1
        if a > b:
            a,b,s = b,a,-s
        if c > d:
            c,d,s = d,c,-s
        if a > c:
            a,c,s = c,a,-s
        if b > d:
            b,d,s = d,b,-s
        if b > c:
            b,c,s = c,b,-s
        if a == b or b == c or c == d:
            return 0
        return s*self.raw_sign(a,b,c,d)

    def circuit(self, five):
        cells = list(combinations(key(*five),4))
        s = {cell: (-1)**i*self.orientation(*cell) for i,cell in enumerate(cells)}
        assert len(s) == 5 and 0 not in s.values()
        A = {cell for cell in s if s[cell] > 0}
        B = set(s)-A
        if len(A) == 3:
            A, B = B, A
        assert (len(A),len(B)) == (2,3)
        return A, B

    def crosses(self, x, y, a, b, c):
        A, _ = self.circuit((x,y,a,b,c))
        return A == {key(x,a,b,c), key(y,a,b,c)}

    def inverse(self, triple):
        V = set().union(*triple)
        assert len(V) == 5
        pair, old = self.circuit(V)
        assert set(triple) == old
        return pair


class Hull:
    """A maintained simplicial hull with signs pointing inwards."""

    def __init__(self, points, facets, inserted):
        self.Z = points
        self.V = set(range(len(points)))
        if not inserted:
            self.V.remove(points.p)
        self.F = {}
        for f in facets:
            self.facet(f)
        self.check()

    def facet(self, f):
        assert f not in self.F
        signs = {self.Z.orientation(*f,x) for x in self.V-set(f)}
        assert signs == {-1} or signs == {1}, (f, signs)
        self.F[f] = signs.pop()

    def check(self):
        assert len(self.F) == 2*len(self.V)-4 and set().union(*self.F) == self.V

    def attach(self, x, y, z, i, j):
        assert x not in self.V
        seen = {f for f,sg in self.F.items() if self.Z.orientation(*f,x) == -sg}
        assert seen == {key(y,z,i), key(y,z,j)}, (x,y,z,i,j,seen)
        for f in seen:
            del self.F[f]
        self.V.add(x)
        for a in (i,j):
            for b in (y,z):
                self.facet(key(x,a,b))
        self.check()

    def connectivity(self):
        G = {v:set() for v in self.V}
        for f in self.F:
            for u,v in combinations(f,2):
                G[u].add(v)
                G[v].add(u)
        assert min(map(len,G.values())) >= 4
        for u in G:
            for v,w in combinations(G[u],2):
                if w in G[v]:
                    assert key(u,v,w) in self.F, (u,v,w)
        return G
