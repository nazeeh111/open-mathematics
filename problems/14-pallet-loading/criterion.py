"""Binary tests for a full strip with one spare period.

RANKS ARE ZERO BASED. A has width b, B width a. A and B are tuples
of nonnegative phase residues measured from the left cut. A port gives
the two counts strictly below its opening. Each shuffle is a tuple
of numbers of Bs preceding successive As. The class Checks represents
an explicit 2-CNF in these comparator variables. It includes only the
additional unary and pair constraints. The caller can ask valid() for
the shuffle and rank conditions, or test() for the entire predicate.

See single-spare.tex, Theorem 1.1 and Corollary 1.2.
"""
from itertools import product
from math import gcd

def step(h,w,label):
    """Least nonnegative multiple of h congruent to label modulo w."""
    return h*((label*pow(h,-1,w))%w)

def times(h,w,labels,path):
    """Earliest accumulated costs at the ranks of the path."""
    out={}
    z=0
    for k in path:
        z+=step(h,w,labels[k]-z)
        out[k]=z
    return out,z

def traversed(p,r):
    return range(p,r) if p<r else range(p-1,r-1,-1)

def valid(u,v,P,W):
    p,q=P
    return (len(W)==u and all(type(c) is int and 0<=c<=v for c in W)
            and all(x<=y for x,y in zip(W,W[1:]))
            and all(x<=q for x in W[:p]) and all(x>=q for x in W[p:]))

def backward(A,D,w):
    return tuple((D-x)%w for x in A)

def cost(a,b,A,B,X,Y):
    _,t=times(a,b,A,traversed(X[0],Y[0]))
    _,s=times(b,a,B,traversed(X[1],Y[1]))
    return t+s

def marker(a,b,A,B,X,D):
    """Yield right pairs i,j whose B must precede A."""
    u,v=len(A),len(B)
    p,q=X
    U,_=times(a,b,A,range(p,u))
    V,_=times(b,a,B,range(q-1,-1,-1))
    for i,j in product(U,V):
        if U[i]+V[j]>D:yield i,j

def barrier(a,b,A,B,X,Y,D):
    """Yield left pair and right pair when 1 -> 0 is forbidden."""
    u,v=len(A),len(B)
    p,q=X
    r,s=Y
    U,_=times(a,b,A,range(u))
    V,_=times(b,a,B,range(v-1,-1,-1))
    for i,j in product(range(u),range(v)):
        first=(U[i]+V[j])%(a*b)
        for k,l in product(range(i,u),range(j,-1,-1)):
            if first+U[k]-U[i]+V[l]-V[j]<=D:
                continue
            if U[k]==U[i] and p<=i<=k<r and j>=q and l<s:
                continue
            if V[l]==V[j] and s<=l<=j<q and i<p and k>=r:
                continue
            yield i,j,k,l

class Checks:
    """Each unary rule requires a comparator. Each pair forbids 1 -> 0.

    For the vertical reflection, the comparator uses reversed truth value.
    """
    def __init__(self,a,b,A,B,X,Y,D):
        A=tuple(A)
        B=tuple(B)
        X=tuple(X)
        Y=tuple(Y)
        if not (all(type(c) is int for c in (a,b,D,*A,*B,*X,*Y))
                and 2<=a<b and gcd(a,b)==1 and D>=0 and len(X)==len(Y)==2
                and all(0<=t<b for t in A) and all(0<=t<a for t in B)
                and len(A)<b and len(B)<a
                and all(0<=p<=len(A) and 0<=q<=len(B) for p,q in (X,Y))):
            raise ValueError("invalid one-period data")
        self.u=u=len(A)
        self.v=v=len(B)
        self.X,self.Y=X,Y
        d=D-cost(a,b,A,B,X,Y)
        self.ok=d>=step(a,b,d)
        self.unary=[]
        self.pairs=[]
        if not self.ok:return
        for flip in (False,True):
            def xy(i,j):
                return (u-1-i,v-1-j) if flip else (i,j)
            for i,j in marker(a,b,A,B,X,D):
                self.unary.append((1,*xy(i,j),not flip))
            for i,j in marker(a,b,backward(A,D,b),backward(B,D,a),Y,D):
                self.unary.append((0,*xy(i,j),not flip))
            for i,j,k,l in barrier(a,b,A,B,X,Y,D):
                self.pairs.append((*xy(i,j),*xy(k,l),not flip))
            A=A[::-1]
            B=B[::-1]
            X=u-X[0],v-X[1]
            Y=u-Y[0],v-Y[1]

    def test(self,L,R):
        if (not self.ok or not valid(self.u,self.v,self.X,L)
                or not valid(self.u,self.v,self.Y,R)):
            return False
        both=L,R
        for side,i,j,req in self.unary:
            if (both[side][i]>j)!=req:return False
        for i,j,k,l,req in self.pairs:
            if (L[i]>j)==req and (R[k]>l)!=req:return False
        return True
