"""Exact feasibility in three dimensions for the two independent roundings.

The constraints are grouped by polygonal line. Inside each group the
planes are ordered facets of a graph in two linear forms, so no more
than two of them can be tight and such a pair must be adjacent. Use a
singleton group for any other halfspace. The polytope must be bounded.
Each (a,b,c,d) stands for a*x+b*y+c*z+d >= 0.

If the vertices span space, take a simplex by successive maximum
distance to the preceding affine span. In simplex coordinates all
points have absolute coordinates at most (4,2,1) by back substitution.
The simplex itself contains a ball of radius 1/(4*sqrt(3)) around
(1/4,1/4,1/4). Reduce the lattice of integer linear forms on these
coordinates by LLL. Nearest-plane rounding finds a lattice point in
the simplex if the first reduced form has norm at least ten. Otherwise
the width along that form is less than 20*sqrt(21). All slices are
solved by the planar envelope and floor sums. All computations use
integers or rational numbers.
"""
from fractions import Fraction
from itertools import combinations, product
from math import ceil, floor, lcm

from integer_strip import _locate

_UNIT = ((1,0,0), (0,1,0), (0,0,1))


def _dot(a, b):
    return a[0]*b[0]+a[1]*b[1]+a[2]*b[2]


def _cross(a, b):
    return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2],
            a[0]*b[1]-a[1]*b[0])


def _add(a, t, b):
    return tuple(x+t*y for x,y in zip(a,b))


def _basis_rows(groups):
    for g,h,j in combinations(groups,3):
        yield from product(g,h,j)
    for i,g in enumerate(groups):
        for left,right in zip(g,g[1:]):
            for j,h in enumerate(groups):
                if i!=j:
                    for row in h:
                        yield left,right,row


def _vertices(groups, inequalities):
    seen = set()
    for x,y,z in _basis_rows(groups):
        a = _cross(y,z)
        d = _dot(x,a)
        if not d:
            continue
        b,c = _cross(z,x),_cross(x,y)
        s = 1 if d<0 else -1
        d = abs(d)
        pt = tuple(s*(x[3]*a[j]+y[3]*b[j]+z[3]*c[j]) for j in range(3))
        if all(_dot(r,pt)+r[3]*d>=0 for r in inequalities):
            exact = tuple(Fraction(v,d) for v in pt)
            if exact not in seen:
                seen.add(exact)
                yield exact


def _project(x, vectors, norms):
    residual = x
    for y,n in zip(vectors,norms):
        residual = _add(residual,-_dot(x,y)/n,y)
    return residual


def _gram(rows):
    basis,norms = [],[]
    for row in rows:
        v = _project(row,basis,norms)
        basis.append(v)
        norms.append(_dot(v,v))
    return basis,norms


def _reduce(columns):
    """LLL in three dimensions with Lovasz parameter 3/4."""
    transform = list(_UNIT)
    rows = list(zip(*columns))
    k = 1
    while k<3:
        basis,norms = _gram(rows)
        for j in reversed(range(k)):
            t = round(_dot(rows[k],basis[j])/norms[j])
            if t:
                rows[k] = _add(rows[k],-t,rows[j])
                transform[k] = _add(transform[k],-t,transform[j])
        mu = _dot(rows[k],basis[k-1])/norms[k-1]
        if norms[k] >= (Fraction(3,4)-mu*mu)*norms[k-1]:
            k += 1
        else:
            for m in (rows,transform):
                m[k-1],m[k] = m[k],m[k-1]
            k = max(1,k-1)
    return rows,transform


def _narrow(vertices, inequalities):
    """An integer point or an integer direction of bounded width."""
    origin = vertices[0]
    offsets = [_add(x,-1,origin) for x in vertices]
    columns,orth,norms = [],[],[]
    for j in range(3):
        residual = [_project(x,orth,norms) for x in offsets]
        i = max(range(len(vertices)), key=lambda r: _dot(residual[r],residual[r]))
        u = residual[i]
        if not any(u):
            # A direction normal to the affine span.
            if not j:
                vec = _UNIT[0]
            elif j==1:
                vec = next(v for axis in _UNIT if any(v:=_cross(axis,columns[0])))
            else:
                vec = _cross(*columns)
            den = lcm(*(x.denominator for x in vec))
            return None,tuple(int(x*den) for x in vec)
        columns.append(offsets[i])
        orth.append(u)
        norms.append(_dot(u,u))
    rows,transform = _reduce(columns)
    basis,norms = _gram(rows)
    # Impose the three integer equations successively. Later corrections
    # lie in directions perpendicular to all previously fixed equations.
    v = (Fraction(1,4),)*3
    for a,z,b,n in zip(rows,transform,basis,norms):
        val = _dot(z,origin)+_dot(a,v)
        v = _add(v,(round(val)-val)/n,b)
    x = origin
    for t,b in zip(v,columns):
        x = _add(x,t,b)
    if all(_dot(r,x)+r[3]>=0 for r in inequalities):
        if any(w.denominator!=1 for w in x):
            raise ArithmeticError("nonintegral lattice point")
        return tuple(map(int,x)),None
    if norms[0]>=100:
        raise ArithmeticError("rounding outside the simplex")
    return None,transform[0]


def _bezout(a,b):
    x,y,u,v = 1,0,0,1
    while b:
        q,r = divmod(a,b)
        a,b = b,r
        x,y,u,v = u,v,x-q*u,y-q*v
    if a<0:
        return -a,-x,-y
    return a,x,y


def _slices(normal, vertices, inequalities):
    """Restrict to each possible integer value of a primitive form."""
    d,x,y = _bezout(*normal[:2])
    g,s,t = _bezout(d,normal[2])
    c = normal[2]//g
    axis = tuple(i//g for i in normal)
    if not d:
        origin,e,f,w = (0,0,c),_UNIT[0],_UNIT[1],_UNIT[0]
    else:
        origin = (s*x,s*y,t)
        e = (-normal[1]//d,normal[0]//d,0)
        f = (-c*x,-c*y,d//g)
        w = (-y,x,0)
    # Every lattice point is i*origin+j*e+k*f, with i the specified
    # primitive form and j the value of w.
    levels = [_dot(z,axis) for z in vertices]
    other = [_dot(z,w) for z in vertices]
    lo,hi = ceil(min(other)),floor(max(other))
    flat = []
    sides = [[],[]]
    for r in inequalities:
        a,b,c,d = _dot(r,e),_dot(r,f),r[3],-_dot(r,origin)
        if b:
            sides[b>0].append((a,c,abs(b),d))
        else:
            flat.append((a,c,d))
    if not all(sides):
        raise ValueError("expected a bounded polytope")
    for side in sides:
        side.sort(key=lambda z: Fraction(z[0],z[2]), reverse=True)
    left,right = ceil(min(levels)),floor(max(levels))
    if right-left>=92:
        raise ArithmeticError("unbounded number of lattice slices")
    for i in range(left,right+1):
        pt = _locate(i,lo,hi,flat,sides)
        if pt is not None:
            return _add(_add(_add((0,0,0),i,origin),pt[0],e),pt[1],f)
    return None


def feasible(groups):
    """One integral point of a bounded polytope, or None."""
    inequalities = tuple(r for g in groups for r in g)
    vertices = []
    for x in _vertices(groups,inequalities):
        if all(v.denominator==1 for v in x):
            return tuple(map(int,x))
        vertices.append(x)
    if not vertices:
        return None
    point,normal = _narrow(vertices,inequalities)
    if point is None:
        point = _slices(normal,vertices,inequalities)
    if point is not None and not all(_dot(r,point)+r[3]>=0 for r in inequalities):
        raise ArithmeticError("bad section")
    return point
