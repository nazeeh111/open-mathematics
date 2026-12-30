"""Five-connected examples with a prescribed cost for every mesh/equator pair.

Floating point is used only to propose coordinates. Tests on those coordinates
and all regular lifting heights are exact.
"""
from fractions import Fraction as Q
from itertools import combinations
from math import pi,cos,sin
from collections import defaultdict
import sys
import lifts
from layers import (check_mesh,check_boundary,layer_order,middle_arcs,edges,grouped_order,
                    sorted_tuple as tet,determinant3 as det3)
from chain import step


class Rings:
    def __init__(self,k):
        m = self.m = 2*k+2
        assert k>=2
        D,A,B = self.D,self.A,self.B = [list(range(u,u+m)) for u in (0,m,2*m)]
        self.p,self.q = p,q = 3*m,3*m+1
        self.P = P = []
        scale = 10**9
        theta = pi/m
        for radius,offset in ((9,-theta),(3,0),(1,theta/1000)):
            for i in range(m):
                angle = 2*i*theta+offset
                P.append((round(scale*radius*cos(angle)),round(scale*radius*sin(angle)),
                          scale,scale*(1+radius**2)))
        P.extend([(0,0,0,1),(0,0,1,1)])
        X,Y,U,V,W = [],[],[],[],[]
        F = self.F = set()
        for i in range(m):
            j = (i+1)%m
            X.append(tet(p,D[i],D[j],A[i]))
            Y.append(tet(p,D[j],A[i],A[j]))
            U.append(tet(p,A[i],A[j],B[i]))
            V.append(tet(p,A[j],B[i],B[j]))
            W.append(tet(p,q,B[i],B[j]))
            F.add(tet(p,D[i],D[j]))
        self.start = (sum(([x,y] for x,y in zip(X,Y)),[])
                      +sum(([U[i],V[i]] for i in [-1]+list(range(m-1))),[])
                      +W[-2:]+W[:-2])
        F.update(tuple(v for v in t if v!=p) for t in self.start)
        check_boundary(P,F)
        self.five_connected()
        check_mesh(P,self.start,F)
        self.moves = {}
        for i in range(0,m-2,2):
            a,b,c,d = A[i+1],B[i],A[i],B[i+1]
            new = (tet(p,b,c,d),tet(a,b,c,d),tet(p,a,c,d))
            support = tet(p,a,b,c,d)
            assert step(P,{U[i],V[i]},support,(c,d)) == set(new)
            self.moves[i] = (U[i],V[i],new)
        for i,j in combinations(self.moves,2):
            assert all(len(set(u)&set(v)) < 3 for u in self.moves[i][2]
                       for v in self.moves[j][2])

    def five_connected(self):
        nb = defaultdict(set)
        for t in self.F:
            for a,b in edges(t):
                nb[a].add(b);nb[b].add(a)
        assert min(map(len,nb.values())) >= 5
        for a,b in combinations(nb,2):
            if b in nb[a]:continue
            for u,v in combinations(nb[a]&nb[b],2):
                assert v in nb[u]  # Every four-cycle has a chord.

    def equator(self,I):
        m,D,A,B = self.m,self.D,self.A,self.B
        path = [self.p]
        for i in range(m-1):
            path.append(D[i])
            if i in I or i==m-2:
                path.append(A[i])
        for i in reversed(range(m-1)):
            path.append(B[i])
            if i==m-2:
                path.append(self.q)
            elif i not in I:
                path.append(A[i])
        path.extend([B[-1],A[-1],D[-1]])
        assert sorted(path)==list(range(len(self.P)))
        return path

    def mesh(self,J):
        seq = self.start.copy()
        for i in J:
            a,b,new = self.moves[i]
            j = seq.index(a)
            assert seq[j+1]==b
            seq[j:j+2] = new
        check_mesh(self.P,seq,self.F)
        return seq

    def lifting(self,J,seq):
        P = self.P
        h = [Q(1) for _ in P]
        h[self.p] = Q(0)
        delta = {}
        def proj(v):
            return (P[v][0],P[v][1],1)
        for i in J:
            r = [self.A[i],self.A[i+1],self.B[i+1]]
            v = self.B[i]
            base = [proj(a) for a in r]
            value = Q(sum(P[u][3]*det3(*(base[:j]+[proj(v)]+base[j+1:]))
                          for j,u in enumerate(r)),P[v][3]*det3(*base))
            assert value>1
            delta[v] = value-1
        if len(J)==len(self.moves):
            for v,d in delta.items():
                h[v]=1+d
            supports={frozenset(a+b) for a,b,_ in self.moves.values()}
            assert lifts.coarse(P,seq,h,True,supports)
        for e in range(0,100,2):
            for v,d in delta.items():
                h[v] = 1+(1+Q(1,2**e))*d
            if lifts.regular(P,seq,h):
                return h
        raise AssertionError("regular lifting check failed")

    def check(self):
        ids = sorted(self.moves)
        subsets = [{v for j,v in enumerate(ids) if (mask>>j)&1}
                   for mask in range(1<<len(ids))]
        costs = [0]*(len(ids)+1)
        for I in subsets:
            C = self.equator(I)
            for group in [set(ids),set(ids)-I]+[{v} for v in ids]:
                parts = [(self.moves[i][0],self.moves[i][1]) for i in group]
                singles = set(self.start)-{v for a,b in parts for v in (a,b)}
                parts += [[t] for t in sorted(singles)]
                assert (grouped_order(self.P,parts,C) is None) == bool(group & I)
        for J in subsets:
            seq = self.mesh(J)
            self.lifting(J,seq)
            for I in subsets:
                C = self.equator(I)
                expected = {tet(self.A[i],self.B[i+1]) for i in I&J}
                expected.update(tet(self.p,self.A[i+1]) for i in I&J)
                assert set(middle_arcs(seq,self.F,C)) == expected
                assert (layer_order(self.P,seq,C) is None) == bool(expected)
                costs[len(I&J)] += 1
        print('k',len(ids),'vertices',len(self.P),'pairs',len(subsets)**2,'costs',costs)


if __name__=='__main__':
    for k in map(int,sys.argv[1:] or (2,3,4)):
        Rings(k).check()
