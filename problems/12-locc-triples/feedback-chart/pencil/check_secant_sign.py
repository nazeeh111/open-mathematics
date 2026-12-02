"""Real kernel and Cayley hyperdeterminant enclosures on two exact triples."""
import json
from itertools import combinations, product as cartesian
from fractions import Fraction as Q
from check_endpoint import (encodings, interval, hull_round, inverse, sqrt_enclosure,
                            determinant, solve)
from check_pair_nodes import HERE, chart_gates, adjoint, conjugate, mul, add, scale

ZERO=(interval(0),interval(0))
ONE=(interval(1),interval(0))
IM=(interval(0),interval(1))
I=[[ONE if i==j else ZERO for j in range(4)] for i in range(4)]


def rounded(z):
    return tuple(hull_round(x) for x in z)


def combine(a,b,k):
    return [[rounded(add(x,mul(k,y))) for x,y in zip(row,col)] for row,col in zip(a,b)]


def times(a,b):
    def dot(row,col):
        z=ZERO
        for x,y in zip(row,col):
            z=add(z,mul(x,y))
        return rounded(z)
    return [[dot(row,col) for col in zip(*b)] for row in a]


def reciprocal(z):
    d=inverse(z[0]*z[0]+z[1]*z[1])
    return rounded(scale(d,conjugate(z)))


def complex_root(z):
    x,y=z
    length=sqrt_enclosure(x*x+y*y)
    if x.lo+x.hi >= 0:
        a=sqrt_enclosure((length+x)*Q(1,2))
        return rounded((a,y*inverse(2*a)))
    b=sqrt_enclosure((length-x)*Q(1,2))
    return rounded((y*inverse(2*b),b))


def eigencolumn(m,vals,j):
    p=I
    for k,v in enumerate(vals):
        if k!=j:
            denom=reciprocal(add(vals[j],scale(-1,v)))
            factor=combine(m,I,scale(-1,v))
            p=times(p,[[rounded(mul(denom,x)) for x in row] for row in factor])
    index=max(range(4),key=lambda i:p[i][i][0].lo)
    norm=inverse(sqrt_enclosure(p[index][index][0]))
    return [rounded(scale(norm,row[index])) for row in p]


def real_forms(m, inverse_pencil=False):
    # det(zI-m)=z^4-c z²+det(m) for a traceless ququart unitary.
    msq=times(m,m)
    c=ZERO
    for i in range(4):
        c=add(c,scale(Q(1,2),msq[i][i]))
    delta=complex_root(add(mul(c,c),scale(-4,determinant(m))))
    a,b=[complex_root(scale(Q(1,2),add(c,scale(sign,delta)))) for sign in (1,-1)]
    vals=[a,scale(-1,a),b,scale(-1,b)]
    columns=[eigencolumn(m,vals,j) for j in range(4)]
    if not inverse_pencil:
        columns=[[conjugate(x) for x in column] for column in columns]
    def swap(x,y):
        return [[rounded(add(mul(x[i],y[j]),mul(y[i],x[j]))) for j in range(4)] for i in range(4)]
    u,v=swap(*columns[:2]),swap(*columns[2:])
    return combine(u,v,ONE),[[rounded(mul(IM,z)) for z in row] for row in combine(u,v,scale(-1,ONE))]


def pivots(matrix):
    # A midpoint calculation proposes a minor. The interval solve certifies it.
    m=[[float((x.lo+x.hi)/2) for x in row] for row in matrix]
    rows,cols=list(range(12)),list(range(8))
    for k in range(6):
        i,j=max(cartesian(range(k,12),range(k,8)),key=lambda ij:abs(m[ij[0]][ij[1]]))
        m[i],m[k]=m[k],m[i];rows[i],rows[k]=rows[k],rows[i]
        for row in m:
            row[j],row[k]=row[k],row[j]
        cols[j],cols[k]=cols[k],cols[j]
        for i in range(k+1,12):
            v=m[i][k]/m[k][k]
            for j in range(k+1,8):m[i][j]-=v*m[k][j]
    return rows[:6],cols[:6],cols[6:]


def verify(gates,sign):
    _,w,v=gates
    factors=[real_forms(w,True),real_forms(v),real_forms(times(adjoint(w),v))]
    cols=[]
    for k,s,t in cartesian(*factors):
        a=times(times(s,k),t)
        skew=[rounded(add(a[i][j],scale(-1,a[j][i]))) for i,j in combinations(range(4),2)]
        cols.append([z[0] for z in skew]+[z[1] for z in skew])
    rows=list(zip(*cols))
    ri,ci,free=pivots(rows)
    minor=[[rows[i][j] for j in ci] for i in ri]
    value=solve(minor,[-rows[i][free[0]] for i in ri])
    tensor=[interval(0)]*8;tensor[free[0]]=interval(1)
    for j,b in zip(ci,value):
        tensor[j]=b
    a,b,c,d,e,f,g,h=tensor
    middle=a*h+d*e-b*g-c*f
    disc=middle*middle-4*(a*d-b*c)*(e*h-f*g)
    assert disc.lo>0 if sign>0 else disc.hi<0
    print("Certified rank-six minor and real secant sign:",sign,
          "enclosure",float(disc.lo),float(disc.hi),flush=True)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("verification requires assertions")
    g,err=encodings()
    gates=[[[tuple(interval(x,err) for x in z) for z in row] for row in m] for m in g]
    verify(gates,-1)
    verify(chart_gates(json.loads((HERE/'pair_nodes_fixture.json').read_text())),1)
