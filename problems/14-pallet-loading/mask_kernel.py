"""Polynomial bit kernel for an orthogonal mask with coprime tile sides.

The optional grid operation in Change maps complete grid tilings
before the clipping of long gaps. kernel does not read a tiling.
"""
from fractions import Fraction as Fr
from math import lcm
from bisect import bisect_right

from wide_masks import Mask, verify, _dimensions


def _dot(row,values):
    return sum(u*v for u,v in zip(row,values) if u)


def _direction(active,d):
    """An integral vector in the nullspace of the active rows, or None."""
    basis = {}
    for row in active:
        v = list(map(Fr,row))
        for k,w in basis.items():
            if v[k]:
                v = [x-v[k]*z for x,z in zip(v,w)]
        pivot = next((i for i,x in enumerate(v) if x),None)
        if pivot is not None:
            basis[pivot] = [x/v[pivot] for x in v]
    if len(basis)==d:
        return None
    free = next(i for i in range(d) if i not in basis)
    u = [Fr(int(i==free)) for i in range(d)]
    for pivot,w in reversed(tuple(basis.items())):
        u[pivot] = -_dot(w,u)
    mult = lcm(*(e.denominator for e in u))
    if u[-1]>0:
        mult = -mult
    return tuple(int(mult*x) for x in u)


def _vertex(A,start):
    d = len(start)
    q = tuple(map(Fr,start))
    for n in range(d+1):
        remaining = [_dot(row,q)-1 for row in A]
        if min(remaining)<0:
            raise ArithmeticError("infeasible iterate")
        direction = _direction([row for row,s in zip(A,remaining) if not s],d)
        if direction is None:
            mult = lcm(*(v.denominator for v in q))
            return tuple(int(v*mult) for v in q)
        rates = [_dot(row,direction) for row in A]
        step = min(s/(-v) for s,v in zip(remaining,rates) if v<0)
        if step<=0:
            raise ArithmeticError("rank failed to increase")
        q = tuple(x+step*u for x,u in zip(q,direction))
    raise ArithmeticError("vertex not reached")


def _coords(z,a,b):
    i,j = z*pow(a,-1,b)%b,z*pow(b,-1,a)%a
    return i,j,(z-i*a-j*b)//(a*b)


def _levels(mask):
    return set(mask.xs),{v for c in mask.columns for pair in c for v in pair}


def _change_mask(mask,fx,fy):
    return Mask(tuple(map(fx,mask.xs)),tuple(tuple((fy(l),fy(r))
                    for l,r in c) for c in mask.columns))


class Change:
    """Change the two tile lengths while preserving a mask's grid minimum."""

    def __init__(self,mask,a,b,*,ranks=False):
        _dimensions(a,b)
        ix,iy = _levels(mask)
        labels = [_coords(z,a,b) for z in ix|iy|{0}]
        I = sorted({i for i,j,q in labels})
        J = sorted({j for i,j,q in labels})
        self.a,self.b,self.original = a,b,mask
        self.I,self.J = I,J
        self.ranks = ranks
        if ranks:
            D = max(len(I),len(J))
            U,V = tuple(range(len(I))),tuple(range(len(J)))
        else:
            start = [a*i for i in I[1:]]+[b*j for j in J[1:]]+[a*b]
            d = len(start)
            forms = []
            for i in range(len(I)):
                for j in range(len(J)):
                    for carry in (0,1):
                        v = [0]*d
                        if i:
                            v[i-1] = 1
                        if j:
                            v[len(I)-2+j] = 1
                        v[-1] = carry
                        forms.append(tuple(v))
            forms.sort(key=lambda v:_dot(v,start))
            A = sorted(set(tuple(q-p for p,q in zip(x,y)) for x,y in zip(forms,forms[1:])))
            ans = _vertex(A,start)
            D = ans[-1]
            U,V = (0,)+ans[:len(I)-1],(0,)+ans[len(I)-1:-1]
            if not 1<=D<=3**d or max(U+V)>=D:
                raise ArithmeticError("side bound")
            tested = [D*u for u in U[1:]]+[(D+1)*v for v in V[1:]]+[D*(D+1)]
            if any(_dot(row,tested)<1 for row in A):
                raise ArithmeticError("comparison reversed")
        self.U,self.V = U,V
        self.c,self.d = D,D+1
        if not ranks:
            self.mask = _change_mask(mask,self.forward,self.forward)

    def forward(self,z):
        i,j,q = _coords(z,self.a,self.b)
        k,l = bisect_right(self.I,i)-1,bisect_right(self.J,j)-1
        return self.c*self.U[k]+self.d*self.V[l]+q*self.c*self.d

    def backward(self,z):
        i,j,q = _coords(z,self.c,self.d)
        k,l = bisect_right(self.U,i)-1,bisect_right(self.V,j)-1
        return self.a*self.I[k]+self.b*self.J[l]+q*self.a*self.b

    def transform(self,grids,*,inverse=False):
        if self.ranks:
            raise ValueError("the rank variant has multiplicities")
        old,new = self.original,self.mask
        a,b,c,d = self.a,self.b,self.c,self.d
        fun = self.forward
        if inverse:
            old,new,a,b,c,d,fun = new,old,c,d,a,b,self.backward
        if not verify(old,a,b,grids):
            raise ValueError("invalid original grid list")
        out = []
        for x,y,w,h,u,v in grids:
            X,Y = fun(x),fun(y)
            W,H = fun(x+w)-X,fun(y+h)-Y
            if W and H:
                s,t = (c,d) if u==a else (d,c)
                out.append((X,Y,W,H,s,t))
        if not verify(new,c,d,tuple(out)):
            raise ArithmeticError("invalid transformed grids")
        return tuple(out)

    def corners(self):
        """Push the signed corner coefficients. Keys are (x,y)."""
        result = {}
        for x,r,c in zip(self.original.xs,self.original.xs[1:],self.original.columns):
            for y,t in c:
                for X,Y,s in ((x,y,1),(x,t,-1),(r,y,-1),(r,t,1)):
                    k = self.forward(X),self.forward(Y)
                    result[k] = result.get(k,0)+s
        return {k:v for k,v in result.items() if v}


def period_limit(k):
    K = k+1
    F = 10**40*K**40*(2*10**17*K**10)**(8*k)
    return 2*F+1


def kernel(mask,a,b):
    """Return the new mask and the two new tile lengths."""
    _dimensions(a,b)
    xs,ys = _levels(mask)
    p = a*b
    periods = period_limit(len(xs)+len(ys))
    def shorten(values):
        ordered = sorted(values)
        if not ordered:
            return {}.__getitem__
        mapping = {ordered[0]:0}
        for x,y in zip(ordered,ordered[1:]):
            n,r = divmod(y-x-1,p)
            mapping[y] = mapping[x] + min(n,periods-1)*p + r+1
        return mapping.__getitem__
    short = _change_mask(mask,shorten(xs),shorten(ys))
    change = Change(short,a,b)
    return change.mask,change.c,change.d
