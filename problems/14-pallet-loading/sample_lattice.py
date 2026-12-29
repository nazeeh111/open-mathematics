"""Exact lattice-point search for the sample bounds in dimensions 2 to 9.

Input rows (a_0,...,a_{d-1},b) have integer entries and mean a*x <= b.
The region must be bounded. It may be empty or lower dimensional.
This implementation uses rational simplex, lattice reduction and slicing.
The polynomial-time theorem for the sample test follows independently
by applying fixed-dimensional integer programming to its inequalities.
"""
from fractions import Fraction
from math import ceil, floor, gcd, lcm

from integer_strip import _locate
from lattice_strip import _bezout


def _dot(u,v):
    return sum(x*y for x,y in zip(u,v) if x and y)


def _adjust(row,z,other):
    if not z:
        return row
    return tuple(v+z*w if w else v for v,w in zip(row,other))


def _unit(d):
    return [tuple(int(i==j) for j in range(d)) for i in range(d)]


class _LP:
    """Rational dictionary simplex with Bland's rule and free coordinates.

    A row means denom*basic = last - row*nonbasic. All rows share
    the absolute basis determinant as their denominator. Cramer's
    rule makes the divisions during each pivot exact.
    """
    def __init__(self,rows):
        self.dim = d = len(rows[0])-1
        k = 2*d
        self.denom = 1
        self.nonbasic = list(range(k+1))
        self.basic = list(range(k+1,k+1+len(rows)))
        self.tab = []
        for v in rows:
            a = v[:-1]
            self.tab.append((*a,*(-x for x in a),-1,v[-1]))
        # One artificial variable, subtracted in every row, suffices.
        r = min(range(len(rows)),key=lambda i:self.tab[i][-1])
        if self.tab[r][-1]<0:
            self._pivot(r,k)
            self._optimize([0]*k+[-1])
            if k in self.basic:
                r = self.basic.index(k)
                if self.tab[r][-1]>0:
                    self.empty = True
                    return
                col = next((j for j,a in enumerate(self.tab[r][:-1]) if a),None)
                if col is None:
                    self.tab.pop(r)
                    self.basic.pop(r)
                else:
                    self._pivot(r,col)
        if k in self.nonbasic:
            col = self.nonbasic.index(k)
            self.nonbasic.pop(col)
            self.tab = [row[:col]+row[col+1:] for row in self.tab]
        self.empty = False

    def _pivot(self,r,c,objective=None):
        row = self.tab[r]
        d = self.denom
        new = abs(row[c])
        sign = 1 if row[c]>0 else -1
        move = tuple(sign*(d if j==c else x) for j,x in enumerate(row))

        def eliminate(old):
            m = old[c]
            if not m and new == d:
                return old
            out = []
            for j,(x,y) in enumerate(zip(old,move)):
                if j == c:
                    out.append(-sign*m)
                else:
                    q,rem = divmod(new*x-m*y, d)
                    if rem:
                        raise ArithmeticError("inexact determinant division")
                    out.append(q)
            return tuple(out)

        self.tab = [move if i==r else eliminate(old)
                    for i,old in enumerate(self.tab)]
        self.denom = new
        self.basic[r],self.nonbasic[c] = self.nonbasic[c],self.basic[r]
        if objective is not None:
            return eliminate(objective)

    def _optimize(self,weights):
        def cost(i):
            return weights[i] if i<len(weights) else 0
        row = (*(-cost(i)*self.denom for i in self.nonbasic),0)
        for i,k in enumerate(self.basic):
            v = cost(k)
            if v:
                a = self.tab[i]
                row = _adjust(row,v,a)
        while True:
            cols = [j for j,v in enumerate(row[:-1]) if v<0]
            if not cols:
                return
            c = min(cols,key=self.nonbasic.__getitem__)
            r = None
            for i,a in enumerate(self.tab):
                if a[c] <= 0:
                    continue
                if r is None:
                    r = i
                    continue
                b = self.tab[r]
                gap = a[-1]*b[c] - b[-1]*a[c]
                if gap < 0 or (not gap and self.basic[i]<self.basic[r]):
                    r = i
            if r is None:
                raise ValueError("unbounded objective")
            row = self._pivot(r,c,row)

    def point(self):
        d = self.dim
        z = [0]*(2*d)
        for i,k in enumerate(self.basic):
            if k<2*d:
                z[k] = self.tab[i][-1]
        return tuple(Fraction(z[i]-z[i+d],self.denom) for i in range(d))

    def maximum(self,direction):
        self._optimize([*direction,*(-x for x in direction)])
        return self.point()


def _primitive(row):
    l = lcm(*(x.denominator for x in row))
    z = [int(l*x) for x in row]
    g = gcd(*z)
    return tuple(x//g for x in z) if g else tuple(z)


def _rounded_simplex(lp):
    """Origin, columns, and either an affine equality or None.

    For each column choose an annihilator of the preceding ones and
    maximize the absolute difference from the origin in that direction.
    If its range is a point, we immediately have a slicing direction.
    """
    base = lp.point()
    normal = _unit(lp.dim)
    cols = []
    while normal:
        z = normal.pop()
        hi = lp.maximum(z)
        lo = lp.maximum(tuple(-t for t in z))
        mid = _dot(z,base)
        pt = hi if _dot(z,hi)-mid >= mid-_dot(z,lo) else lo
        v = _adjust(pt,-1,base)
        e = _dot(z,v)
        if not e:
            return base,cols,z
        cols.append(v)
        normal = [_primitive(_adjust(w,-_dot(w,v)/e,z)) for w in normal]
    return base,cols,None


def _gram(rows):
    ortho,norm = [],[]
    for row in rows:
        current = row
        for b,l in zip(ortho,norm):
            current = _adjust(current,-Fraction(_dot(row,b),l),b)
        ortho.append(current)
        norm.append(_dot(current,current))
    return ortho,norm


def _lll(columns):
    """Size reduction and Lovasz swaps, with a unimodular transform."""
    d = len(columns)
    trans = _unit(d)
    scale = lcm(*(v.denominator for c in columns for v in c))
    a = [tuple(int(v*scale) for v in r) for r in zip(*columns)]
    i = 1
    while i<d:
        ortho,norm = _gram(a)
        for j in reversed(range(i)):
            k = round(Fraction(_dot(a[i],ortho[j]),norm[j]))
            if k:
                a[i] = _adjust(a[i],-k,a[j])
                trans[i] = _adjust(trans[i],-k,trans[j])
        u = Fraction(_dot(a[i],ortho[i-1]),norm[i-1])
        if norm[i] >= (Fraction(3,4)-u*u)*norm[i-1]:
            i += 1
        else:
            for m in (a,trans):
                m[i-1],m[i] = m[i],m[i-1]
            i = max(1,i-1)
    return [tuple(Fraction(x,scale) for x in row) for row in a],trans


def _decide_lp(lp,rows):
    base,columns,z = _rounded_simplex(lp)
    if z is not None:
        return None,z
    a,trans = _lll(columns)
    basis,norms = _gram(a)
    d = lp.dim
    v = (Fraction(1,d+1),)*d
    for b,z,u,l in zip(a,trans,basis,norms):
        value = _dot(z,base)+_dot(b,v)
        v = _adjust(v,(round(value)-value)/l,u)
    x = base
    for t,row in zip(v,columns):
        x = _adjust(x,t,row)
    if any(u.denominator!=1 for u in x):
        raise ArithmeticError("nonintegral nearest-plane result")
    if all(_dot(r,x)<=r[-1] for r in rows):
        return tuple(map(int,x)),None
    return None,trans[0]


def _unimodular(z):
    """Return columns so z times the resulting matrix is (1,0,...,0)."""
    cols = _unit(len(z))
    a = z[0]
    for i,b in enumerate(z[1:],1):
        if not b:
            continue
        g,s,t = _bezout(a,b)
        old = cols[0]
        cols[0] = tuple(s*x+t*y for x,y in zip(old,cols[i]))
        cols[i] = tuple((-b*x+a*y)//g for x,y in zip(old,cols[i]))
        a = g
    if a<0:
        cols[0] = tuple(-v for v in cols[0])
    if abs(a)!=1:
        raise ArithmeticError("expected primitive normal")
    return cols


def _planar(rows):
    # Coordinates of arbitrary sign.  Obtain the two finite x bounds by LP.
    lp = _LP(rows)
    if lp.empty:
        return None
    lo = ceil(lp.maximum((-1,0))[0])
    hi = floor(lp.maximum((1,0))[0])
    if lo>hi:
        return None
    flat = []
    sides = [[],[]]
    for a,b,c in rows:
        if b:
            sides[b<0].append((-a,c,abs(b),0))
        else:
            flat.append((-a,c,0))
    for side in sides:
        side.sort(key=lambda z:Fraction(z[0],z[2]),reverse=True)
    return _locate(0,lo,hi,flat,sides)


def lattice_point(rows):
    """An integer point satisfying all rows, or None if none exists."""
    if not rows:
        raise ValueError("no bounds")
    d = len(rows[0])-1
    if d<2 or d>9:
        raise ValueError("requires dimension two through nine")
    if any(len(r)!=d+1 or any(type(x) is not int for x in r) for r in rows):
        raise ValueError("expected equal-length integer rows")
    # Tighten each right-hand side to the last attainable integer level.
    caps = {}
    for row in rows:
        g = gcd(*row[:-1])
        if not g:
            if row[-1]<0:
                return None
            continue
        a = tuple(x//g for x in row[:-1])
        b = row[-1]//g
        if b<caps.get(a,b+1):
            caps[a] = b
    rows = [a+(b,) for a,b in caps.items()]
    if d==2:
        return _planar(rows)
    lp = _LP(rows)
    if lp.empty:
        return None
    base = lp.point()
    if all(v.denominator==1 for v in base):
        return tuple(map(int,base))
    pt,z = _decide_lp(lp,rows)
    if pt is not None:
        return pt
    z = _primitive(z)
    left = ceil(_dot(z,lp.maximum(tuple(-v for v in z))))
    right = floor(_dot(z,lp.maximum(z)))
    if left>right:
        return None
    # Constant for fixed d, from the simplex and the reduced basis.
    if (right-left)**2 > 4**d*(d+1)**2*d*2**d:
        raise ArithmeticError("width exceeds the simplex estimate")
    origin,*cols = _unimodular(z)
    data = [(*(_dot(v,c) for c in cols),v[-1],_dot(v,origin)) for v in rows]
    for i in range(left,right+1):
        sub = [(*r[:-2],r[-2]-i*r[-1]) for r in data]
        y = lattice_point(sub)
        if y is not None:
            x = tuple(i*j for j in origin)
            for k,c in zip(y,cols):
                x = _adjust(x,k,c)
            if not all(_dot(r,x)<=r[-1] for r in rows):
                raise ArithmeticError("slice violates original constraint")
            return x
    return None
