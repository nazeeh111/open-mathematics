"""Three changing columns on the first side, two on the second.

Use exact integer linear bands at 18 frequencies. The primitive root
calculation at the end is done in two small prime fields.
"""
from functools import lru_cache
from math import isqrt
assert __debug__
def one(j=0):return [int(i==j%37)for i in range(37)]
def C(j):return [a+b for a,b in zip(one(j),one(-j))]
def add(*pairs):return [sum(c*v[i]for c,v in pairs)for i in range(37)]
def mul(u,v):
    nz=[(i,x)for i,x in enumerate(u)if x]
    return [sum(x*v[k-i]for i,x in nz)for k in range(37)]
def dot(a,b):return sum(s*t for s,t in zip(a,b))
@lru_cache(None)
def expr(j,s):
    # The bound on the square of the real part uses d=2-L_{2s} and D=4d.
    d=add((2,one()),(-1,C(2*s)))
    D=add((4,d))
    diff=add((1,C(1)),(-1,C(j)))
    a=add((1,D),(1,mul(diff,diff)))
    b=mul(D,add((9,C(1)),(9,C(j))))
    c=mul(D,add((344,one()),(-81,d)))
    Q=add((1,mul(b,b)),(4,mul(a,c)))
    return D,a,b,c,Q
@lru_cache(None)
def probes():
    u=[9856,9429,8730,7780,6607,5243,3729,2107,424,-1270,-2928,-4502,-5946,-7220,-8285,-9112,-9677,-9964]
    w=[-2*sum(u)]+u+u[::-1]
    assert sum(w)==0
    c=mul(w,w)
    return [[c[k*i%37]for i in range(37)]for k in range(1,19)]
def free(j):
    v=[k for k in range(2,19)if k!=j]
    return v[:16]
def bands(j,s,e):
    D,a,b,c,Q=expr(j,s)
    for test in probes():
        bnd=isqrt(test[0]*dot(Q,test))
        u=mul(a,test)
        assert u[1:]==u[:0:-1]
        if j:
            row=[4*(u[i]-u[0])for i in free(j)]
            v=2*((18+e)*u[0]-18*(u[1]+u[j]))
        else:
            row=[4*(u[i]-u[18])for i in free(j)]
            v=2*(-9*u[0]-18*u[1]+(e+9)*u[18])
        yield row+[v+dot(b,test),bnd]
def bounds(B):
    # Sum of squares of 18 necessary linear forms, with integer weights.
    # Use the fraction-free symmetric elimination pivots to bound each prefix.
    D=2**62;scale=2**19
    w=[(D*D)//(v[-1]**2) for v in B]
    assert min(w)>0
    M=[[sum(z[j]*z[k]*q for z,q in zip(B,w))for k in range(17)]for j in range(17)]
    den=1
    for i in range(17):
        v=M[0];p=v[0]
        if i==16 and not p:
            yield [0]*17;break
        assert p>0
        r=[0]*i+[(1 if x>=0 else -1)*isqrt((x*scale)**2//(den*p*D**2))for x in v]
        assert 9*sum(map(abs,r))<2**30
        yield r
        nums=[[x*p-row[0]*b for x,b in zip(row[1:],v[1:])]for row in M[1:]]
        assert all(value%den==0 for row in nums for value in row)
        M=[[value//den for value in row]for row in nums]
        den=p
def input_for(j,s,e):
    b=list(bands(j,s,e))
    assert all(r[-1]>0 and 9*sum(map(abs,r))<2**62 for r in b)
    return ''.join(' '.join(map(str,row))+'\n'for row in [[j,s,e],*b,*bounds(b)])
def allkeys():return [(j,s,e)for j in [0,*range(2,19)]for s in range(1,19)for e in ([-1,1]if j else [1])]
