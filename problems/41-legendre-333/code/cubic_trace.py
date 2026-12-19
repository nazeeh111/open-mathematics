"""Four certificates excluding ideal orientations by an exact trace bound.

Each 72 by 72 matrix gives a basis, not a list of short elements.
The verifier recomputes membership, index, metric and the integer search.
"""
from math import isqrt
from cubic_arithmetic import J, factors, stable
from cubic_symbols import period, subgroup

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

H=(1,211,232)
assert pow(211,2,333)==232 and pow(211,3,333)==1
BASIS=[tuple((37*r+9*2**k)*u%333 for u in H)
       for r in range(6)for k in range(12)]


def least(pattern):
    return min(tuple(sorted((p,u*h%333)for p,h in pattern))
               for u in stable(37))


def index(rows):
    m=[list(x)for x in rows]
    prev=1
    for i in range(71):
        j=next(j for j in range(i,72)if m[j][i])
        m[i],m[j]=m[j],m[i]
        a=m[i][i]
        for k in range(i+1,72):
            b=m[k][i]
            for l in range(i+1,72):
                m[k][l],r=divmod(a*m[k][l]-b*m[i][l],prev)
                assert not r
        prev=a
    return abs(m[-1][-1])


def constraints(S,row,pattern,rows):
    assert len(rows)==72 and all(len(y)==72 for y in rows)
    assert all(isinstance(x,int) for y in rows for x in y)
    assert len(pattern)==len(set(pattern))
    P={p for p,e in factors(row.q)}
    assert {p for p,h in pattern}==P and not P.intersection((3,37))
    for p,e in factors(row.q):
        assert e==1
        # Prime labels of the zero part of the divisor. Test all independent
        # coordinates of an evaluation, then take the full Frobenius orbit.
        missing={h for l,h in pattern if l==p}
        assert len(missing)==36
        roots=S.roots(p)
        while missing:
            h=min(missing)
            orbit={h*g*u%333 for g in H for u in subgroup(p,10)}
            assert orbit<=missing
            missing-=orbit
            for j in range(period(p)):
                values=[sum(roots[h*i%333][j]for i in b)%p for b in BASIS]
                assert all(not sum(x*y for x,y in zip(v,values))%p for v in rows)
    assert index(rows)==row.q**12


def convolution(a,b):
    return [sum(x*b[d-i]for i,x in enumerate(a))for d in range(37)]


def form(row,rows):
    M,*v=row.periods()
    a=[M]+[v[J[j]%3]for j in range(1,37)]
    w=convolution([a[2*j%37]for j in range(37)],[a[4*j%37]for j in range(37)])
    r=convolution(a,w)
    assert r[0]-r[1]==row.q and len(set(r[1:]))==1
    # Tr_{K/Q}(b_i * conjugate(b_j) * q/T).
    def tr(x):
        return (6 if not x%9 else -3 if not x%3 else 0)*(36 if not x%37 else -1)
    A=[sum(c*tr(i+9*h) for h,c in enumerate(w))for i in range(333)]
    metric=[[sum(A[i-j]for i in u for j in v)for v in BASIS]for u in BASIS]
    assert metric==list(map(list,zip(*metric)))
    prod=[[sum(a*b for a,b in zip(x,z)) for z in metric] for x in rows]
    return [[sum(a*b for a,b in zip(x,y))for y in rows]for x in prod]


def empty(G,bound):
    # Fraction-free symmetric elimination. Preserve all the pivot rows,
    # so the off-diagonal entries give the centers in the recursion.
    n=len(G)
    D=[1]
    for j in range(n):
        a=G[j][j]
        assert a>0
        for i in range(j+1,n):
            for k in range(i,n):
                w=a*G[i][k]-G[j][i]*G[j][k]
                G[i][k],r=divmod(w,D[-1])
                assert r==0
        D.append(a)
    visits=0
    x=[0]*n
    def extend(j,r):
        nonlocal visits
        visits+=1
        if j<0:
            assert not any(x)
            return
        v=sum(G[j][k]*x[k]for k in range(j+1,n))
        delta=isqrt(r*D[j])
        m=D[j+1]
        for u in range(-((delta+v)//m),(delta-v)//m+1):
            w=v+u*m
            h,rem=divmod(r*D[j]-w*w,m)
            assert rem==0 and h>=0
            x[j]=u
            extend(j-1,h)
        x[j]=0
    extend(n-1,bound*D[-1])
    return visits


def verify(S,row,patterns,certs):
    allowed=set(patterns)
    checked=set()
    nodes=[]
    for labels,rows in certs:
        pat=tuple(map(tuple,labels))
        assert pat in allowed and pat not in checked
        checked.add(pat)
        constraints(S,row,pat,rows)
        nodes.append(empty(form(row,rows),216*row.q))
    assert checked==allowed
    return nodes
