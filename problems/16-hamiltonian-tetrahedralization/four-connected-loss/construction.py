"""Build the old and enlarged examples. Internal vertex labels start at zero."""
from collections import Counter
from itertools import combinations
from geometry import Points, Hull, key


def shell(cells):
    f = Counter(t for c in cells for t in combinations(c,3))
    assert max(f.values()) <= 2
    return {t for t,k in f.items() if k == 1}


def adjacent(t,u):
    return len(set(t) & set(u)) == 3


class Example:
    def __init__(self, k, b=None):
        assert k >= 0
        if b is None:
            b = 3*k+2
        assert b >= 1
        self.b, self.k = b,k
        m = self.m = 6*b+6
        self.centers = [5+6*i for i in range(b)]
        self.Z = Z = Points(m)
        a,c,p,d,r = Z.a,Z.c,Z.p,Z.d,Z.r
        self.T = [key(a,c,r[i],r[i+1]) for i in range(m)]
        self.W = [key(c,d,r[i],r[i+1]) for i in range(m-1)]
        self.X, self.Y = key(p,a,c,r[0]), key(p,a,c,d)
        self.F, self.G = key(a,c,r[0]), key(a,c,d)
        base = self.T+self.W
        self.Q = Hull(Z,shell(base),False)
        self.P = Hull(Z,shell(base+[self.X,self.Y]),True)
        self.cells = set(base)
        self.blocks = {}
        self.horiz = {}
        self.rung = {}
        self.gadgets = []
        self.initial()
        self.extras()
        self.tails()
        self.orders()
        assert len(Z) == 2*m+6*b+6+4*k
        assert len(self.cells) == 4*m+3+11*b+8*k
        self.Q.connectivity()
        self.P.connectivity()
        self.verify()
        self.old_cycle()

    def pair(self, x,y,u,v, twin=False):
        """Add w near x at the common edge xy. Return w and the two cones."""
        w = self.Z.twin(x) if twin else self.Z.point(x,y,u,v)
        for H in (self.Q,self.P):
            H.attach(w,x,y,u,v)
        L,R = key(w,x,y,u),key(w,x,y,v)
        self.cells.update((L,R))
        return w,L,R

    def initial(self):
        a,c,p,d,r = self.Z.a,self.Z.c,self.Z.p,self.Z.d,self.Z.r
        u,v = r[:2]
        y,Y1,Y2 = self.pair(u,d,v,c)
        _,T1,T2 = self.pair(y,u,v,c)
        z,Z1,Z2 = self.pair(v,d,y,r[2])
        s,S1,S2 = self.pair(y,d,c,z)
        self.start = [S2,S1,Y2,T2,T1,Y1,Z1,Z2]
        self.leftbase = s,z,y,d
        self.left_alt = [Y1,T1,T2,Y2,S1,S2,Z1,Z2]

    def blocker(self, alpha,t0,t1,t2,t3):
        v,A,B = self.pair(t1,alpha,t0,t2)
        w,C,D = self.pair(t2,alpha,v,t3)
        x,E,F = self.pair(v,alpha,t0,w)
        _,G,H = self.pair(w,alpha,t3,x)
        order = [A,E,F,H,G,D,C,B]
        self.gadgets.append((order, [key(alpha,t0,t1),key(alpha,t1,t2),key(alpha,t2,t3)]))
        return order

    def extras(self):
        a,d,r,m = self.Z.a,self.Z.d,self.Z.r,self.m
        for j in self.centers:
            before = self.cells.copy()
            z,U,V = self.pair(r[j],r[j+1],a,d)
            w,X,Y = self.pair(z,a,r[j],r[j+1], twin=True)
            pair = self.Z.inverse([U,X,Y])
            self.cells.difference_update([U,X,Y])
            self.cells.update(pair)
            self.rung[j] = [key(a,w,r[j],r[j+1]),key(w,z,r[j],r[j+1]),V]
            self.horiz[j-1] = self.blocker(a,r[j-2],r[j-1],r[j],w)
            self.horiz[j+2] = self.blocker(d,r[j+3],r[j+2],r[j+1],z)[::-1]
            self.blocks[j] = self.cells-before
            assert len(self.blocks[j]) == 19
        for i in range(2,m-1):
            if any(j-1 <= i <= j+2 for j in self.centers):
                continue
            v,U,V = self.pair(r[i], a if i%2 == 0 else d, r[i-1],r[i+1])
            self.horiz[i] = [U,V]
        for j in self.centers:
            self.blocks[j].update(self.W[j-2:j+3])
            self.blocks[j].update(self.horiz[j-2]+self.horiz[j+3])
            assert len(self.blocks[j]) == 28
        assert len(set().union(*self.blocks.values())) == 28*self.b

    def arm(self, basis):
        parts = []
        for _ in range(2*self.k):
            x,y,u,v = basis
            w,L,R = self.pair(x,y,u,v)
            parts.append((basis,w,L,R))
            basis = w,u,y,x
        return parts

    def tails(self):
        r,d,a = self.Z.r,self.Z.d,self.Z.a
        g,G1,G2 = self.pair(r[-2],d,a,r[-3])
        self.end = [G1,G2]
        self.left = self.arm(self.leftbase)
        self.right = self.arm((g,r[-3],r[-2],d))

    def release(self, arm, near):
        """Replace the base owner by the route that spends no endpoint."""
        first = key(*arm[0][0])
        out = [first]
        for j,(basis,w,L,R) in enumerate(arm):
            host = key(*basis)
            if not j%2:
                i = out.index(host)
                A,B = self.Z.inverse([host,L,R])
                if not adjacent(A, out[i-1] if i else near):
                    A,B = B,A
                out[i:i+1] = [A,B]
            else:
                selected = [i for i,t in enumerate(out) if adjacent(t,L) or adjacent(t,R)]
                i,jj = selected
                assert jj == i+1
                if not adjacent(out[i],L):
                    L,R = R,L
                out[i+1:i+1] = [L,R]
        return out

    def orders(self):
        T,W = self.T,self.W
        normal_l = [c for _,_,L,R in self.left[::-1] for c in (L,R)]
        normal_r = [c for _,_,L,R in self.right for c in (R,L)]
        left = normal_l+self.start+[W[1],W[0],T[0],T[1]]
        right = [T[-1]]+self.end+normal_r
        free_l = self.release(self.left,self.left_alt[4]) if self.left else [self.left_alt[5]]
        free_r = self.release(self.right,W[-1]) if self.right else [self.end[1]]
        opened_l = [T[0],W[0]]+self.left_alt[:5]+free_l+self.left_alt[6:]+[W[1],T[1]]
        opened_r = free_r+[self.end[0],T[-1]]
        middle = []
        for i in range(2,self.m-1):
            middle.extend(self.horiz.get(i,[]))
            X = [T[i]]+self.rung.get(i,[])+[W[i]]
            middle.extend(X if i%2 == 0 else X[::-1])
        self.Q0 = left+middle+right
        self.QF = opened_l+middle+right
        self.QG = left+middle+opened_r
        self.QFG = opened_l+middle+opened_r
        self.P1 = self.QG + [self.Y,self.X]
        self.P2 = self.QFG + [self.Y,self.X]

    def old_cycle(self):
        """Open the two arms, then change each central column by three flips."""
        Z = self.Z
        r,a,c,d = Z.r,Z.a,Z.c,Z.d
        left = self.release(self.left,self.left_alt[4]) if self.left else [self.left_alt[5]]
        right = self.release(self.right,self.W[-1]) if self.right else [self.end[1]]
        upper,lower = [],[]
        for i in range(self.m-1):
            if i >= 2:
                A = upper if i%2 == 0 else lower
                A.extend(self.horiz.get(i,[]))
            if i == 1:
                lower.extend(self.left_alt[:5]+left+self.left_alt[6:])
            if i not in self.rung:
                upper.append(self.T[i])
                lower.append(self.W[i])
                continue
            U,M,V = self.rung[i]
            z, = set(V)-set(self.W[i])
            w, = set(U)-set(self.T[i])
            y,h = r[i:i+2]
            Ta, Tb = Z.circuit(set(U)|set(self.T[i]))
            Wa, Wb = Z.circuit(set(V)|set(self.W[i]))
            assert Ta == {U, self.T[i]} and Wa == {V, self.W[i]}
            tx = key(c,w,y,h)
            wx = key(c,z,y,h)
            mid = Z.inverse([tx,M,wx])
            up = [key(a,c,w,y),key(c,w,z,y),key(c,w,z,h),key(a,c,w,h)]
            bot = [key(c,d,z,y),key(c,d,z,h)]
            assert set(up+bot) == (Tb|Wb|mid)-{tx,wx}
            upper.extend(up)
            lower.extend(bot)
        C = upper+[self.T[-1],self.end[0]]+right[::-1]+lower[::-1]
        assert len(C) == len(set(C))
        assert len(self.cells-set(C)) == 6*self.k+5*self.b
        assert shell(C) == set(self.Q.F)
        for i,c in enumerate(C):
            assert adjacent(c,C[i-1]), (i,C[i-1],c)
        self.QC = C

    def verify(self):
        assert set(self.Q0) == self.cells
        for path,C,lost in [(self.Q0,self.Q,0),(self.QF,self.Q,3),(self.QG,self.Q,3),
                              (self.QFG,self.Q,6),(self.P1,self.P,3),(self.P2,self.P,6)]:
            assert len(path) == len(set(path)), path
            assert set(self.T) <= set(path)
            assert len(self.cells-set(path)) == self.k*lost
            assert shell(path) == set(C.F)
            seq = path[1:]+(path[:1] if path is self.P2 else [])
            for t,u in zip(path,seq):
                assert adjacent(t,u), (path.index(t),t,u)
        assert all(set(self.F)<set(w[0]) for w in [self.QF,self.QFG])
        assert all(set(self.G)<set(w[-1]) for w in [self.QG,self.QFG])


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    for k in (0,1,2):
        t = Example(k)
        print(len(t.Z), len(t.Q0), len(t.P1), len(t.P2),len(t.QC), 'orders accepted')
