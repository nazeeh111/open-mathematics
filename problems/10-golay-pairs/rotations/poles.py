"""Exact arithmetic for the two nondyadic parameters in rotations.tex.

Only nonnegative integer exponents occur.  A polynomial is a coefficient
list, in increasing order.  The bivariate check uses X=z, Y=z^16 and
decodes every exponent smaller than 16 in X before comparing valuations.
"""
from itertools import product as choices
from math import gcd, isqrt
from collections import Counter

signs = (-1, 1)


def odd(x):
    return x // (x & -x)


def permitted(d):
    d = odd(d)
    if d == 1:
        return False
    for p in range(3, d+1, 2):
        if d % p:
            continue
        if p % 4 == 3:
            return False
        while d % p == 0:
            d //= p
    return d == 1


def candidates(m):
    # If i is one of two indices then P_i/D_i < 2m/5.
    options = [(t,d,odd(d),odd(t*t+d*d))
               for d in range(5, (4*m-1)//5+1) if permitted(d)
               for t in range(1, isqrt(4*m*odd(d)//5)+1)
               if gcd(t,d)==1 and 5*odd(t*t+d*d)<2*m*odd(d)]
    return [(t,d,u,e,m*D*E//(P*Q))
            for i,(t,d,D,P) in enumerate(options) for u,e,E,Q in options[i:]
            if m*D*E%(P*Q)==0]


def add(A,B):
    return [x+y for x,y in zip(A+[0]*max(0,len(B)-len(A)),
                                B+[0]*max(0,len(A)-len(B)))]


def convolution(A,B):
    out = [0]*(len(A)+len(B)-1)
    for i,x in enumerate(A):
        if x:
            for j,y in enumerate(B):
                out[i+j] += x*y
    return out


def chain(*mats):
    A = mats[0]
    for B in mats[1:]:
        A = [[add(convolution(row[0],B[0][j]),convolution(row[1],B[1][j]))
              for j in range(2)] for row in A]
    return A


def R(t,d=1):
    return [[[d],[-t]],[[t],[d]]]


def delay(i):
    return [[[1],[0]],[[0],[0]*i+[1]]]


def div(A,d):
    assert all(x%d==0 for row in A for poly in row for x in poly)
    return [[[x//d for x in poly] for poly in row] for row in A]


def core(k,b,a,p,ordinaries):
    # First 3 bridges are F,F^T,F, each with k ordinary rotations.
    F,T=[],[]
    for i in range(k+1):
        F.append(delay(4**i))
        T.insert(0,delay(4**i))
        if i<k:
            F.append(R(ordinaries[i]))
            T.insert(0,R(-ordinaries[i]))
    return div(chain(R(a,2),*F,R(p,5),*T,R(a,13),*F,
                     R(p if b==8 else -3*p,b)),65)


def ranges():
    options=candidates(85)
    assert options==[(1,5,1,13,5),(1,5,16,13,1),(2,5,3,29,1)]
    print("two denominators", options)
    for b,r in ((8,2),(2,1)):
        seen=set()
        for a,p,*H in choices(signs,repeat=r+2):
            A=core(r,b,a,p,H)
            for j in range(2):
                coeff=[abs(x) for row in A for x in row[j] if x]
                if b==8:
                    assert sum(coeff)==71*16
                else:
                    coeff=coeff+[2*x for x in coeff]
                    assert len(coeff)==60 and coeff.count(8)==8
                seen.add(tuple(sorted(Counter(coeff).items())))
        print("interior",b,r,sorted(seen))


def minpair(poly):
    pairs=[(i%16,i//16) for i,x in enumerate(poly) if x%2]
    assert pairs
    a,b=map(min,zip(*pairs))
    assert (a,b) in pairs
    return a,b


def bridge():
    table = {}
    ends=0

    def step(W,i,j):
        nonlocal ends
        # X degree at most 3+2+1, Y degree at most 3+1. Substituting
        # X=z, Y=z^16 therefore does not merge distinct monomials.
        assert 3+max(j-1,0)+i<=6 and 3+min(1,j)<=4
        if i+j==4:
            assert (i,j)==(1,3)
            ends+=1
            return
        M=[[minpair(f) for f in row] for row in W]
        diff=lambda a,b:tuple(x-y for x,y in zip(a,b))
        L=diff(M[0][0],M[1][0])
        R0=diff(M[0][0],M[0][1])
        assert L==(1-i,0)
        assert R0 in ([(0,1)] if j==0 else
                      [(1,0),(-1,0)] if j<3 else [(0,0)])
        table.setdefault((i,j),set()).add((L,R0))
        for h in signs:
            if L==(1,0):
                step(div(chain(R(h),delay(1),W),2),i+1,j)
            if R0 in ((0,1),(1,0)):
                step(div(chain(W,delay(16 if j==0 else 1),R(h)),2),i,j+1)
    for a,p,h in choices(signs,repeat=3):
        F=[delay(1),R(h),delay(16)]
        T=[delay(16),R(-h),delay(1)]
        U=div(chain(R(a,2),*F,R(p,5),*T,R(a,13),*F,R(p,8)),65)
        step(U,0,0)
    assert len(table)==7 and ends
    for k,v in sorted(table.items()):
        print("contacts", k, sorted(v))
    print("ordered four-division paths",ends)


def binary(A):
    return [[sum((x%2)<<i for i,x in enumerate(f)) for f in row] for row in A]


def outer(u,v):
    # Product over F_2[T], with polynomials encoded least-bit first.
    def scalar(a,b):
        z=0
        while a:
            z^=(a&-a)*b
            a&=a-1
        return z
    return [[scalar(x,y) for y in v] for x in u]


def least(x):
    assert x
    return (x & -x).bit_length()-1


def single():
    count=0
    for b in (2,8):
        for s,p,h in choices(signs,repeat=3):
            U=core(0,b,s,p,())
            assert all(len(f)<=4 for row in U for f in row)
            f=(2,1)
            g=(13,11)
            assert binary(U)==outer((6,3),f)
            L=div(chain(R(h),delay(1),U),2)
            R1=div(chain(U,delay(1),R(h)),2)
            assert binary(L) in [outer(v,f) for v in (g,g[::-1])]
            if b==2:
                assert binary(R1) in [outer(f,v) for v in (g,g[::-1])]
            else:
                assert binary(R1) in [outer((4,2),v) for v in (f,f[::-1])]
            for k in signs:
                V=div(chain(L,delay(1),R(k)),2)
                if b==2:
                    assert max(abs(x) for row in V for p0 in row for x in p0)==2
                    assert all(p0[0]%2 for row in V for p0 in row)
                else:
                    b0 = binary(V)
                    assert any(b0==[[10,28][::i],[14,20][::i]][::j]
                               for i,j in choices(signs,repeat=2))
                    V=chain(R1,delay(1),R(k))
                    if not any(x%2 for row in V for p0 in row for x in p0):
                        V=div(V,2)
                        assert binary(V) in ([[20,28],[14,10]],[[28,20],[10,14]])
                count+=1
    print("one delay",count)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    ranges()
    single()
    bridge()
