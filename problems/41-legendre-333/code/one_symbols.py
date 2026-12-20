"""Residue characters at conductors 111 and 333, with normalized order-19 exponents."""
from collections import Counter
from functools import cache
from math import gcd
from pathlib import Path

if not __debug__:
    raise SystemExit('Enable assertions.')
E=Path(__file__).resolve().parents[1]/'evidence'
F19=((18,15),(18,17),(8,10),(12,9))


def check_characters():
    for x,y in F19:
        m=3 if x==18 else 9
        ex={pow(2,i,m):i for i in range(m-1 if m==3 else 6)}
        ey={pow(2,i,37):i for i in range(36)}
        assert pow(x,len(ex),19)==pow(y,18,19)==1
        assert x!=1 and y!=1
        if m==9:assert pow(x,2,19)!=1 and pow(x,3,19)==18
        assert not sum(k*pow(x,ex[k%m],19)*pow(y,ey[k%37],19)
                       for k in range(1,37*m)if gcd(k,37*m)==1)%19


@cache
def root(p,n):
    assert (p-1)%n==0
    for k in range(2,p):
        x=pow(k,(p-1)//n,p)
        if x==1:continue
        if n==9:
            if pow(x,3,p)==1:continue
            if pow(x,3,p)!=root(p,3):x=pow(x,-1,p)
            assert pow(x,3,p)==root(p,3)
        assert pow(x,n,p)==1
        return x
    raise ValueError('No root')


def trace(t,n,p):
    a,b=2,t
    for bit in bin(n)[2:]:
        c=(a*b-t)%p
        if bit=='0':a,b=(a*a-2)%p,c
        else:a,b=c,(b*b-2)%p
    return a


@cache
def real_root(p,n):
    if p%n==1:
        z=root(p,n)
        return (z+pow(z,-1,p))%p
    assert p%n==n-1
    for t in range(3,p):
        if pow(t*t-4,(p-1)//2,p)!=p-1:continue
        a=trace(t,(p+1)//n,p)
        if trace(a,3 if n==9 else 1,p)==2:continue
        assert trace(a,n,p)==2
        return a
    raise ValueError('No trace')


def symbol(p,x,y):
    """Products modulo T^19-1. Read the index only modulo Phi_19."""
    m=3 if x==18 else 9
    assert p%m==1 and p%37 in (1,36)and p!=19
    t=real_root(p,37)
    z=root(p,m)
    step=(2*p.bit_length()+12)//8
    B=1<<(8*step)
    mask=B-1
    modulus=B**19-1
    def unpack(v):
        return [(v>>(i*8*step))&mask for i in range(19)]
    def pack(u):
        return sum(a<<(i*8*step)for i,a in enumerate(u))
    def mul(u,v):
        # Each coefficient in the cyclic product is <19 p^2 <B.
        return pack(a%p for a in unpack((u*v)%modulus))
    def power(v,k):
        w=1
        for c in bin(k)[2:]:
            w=mul(w,w)
            if c=='1':w=mul(w,v)
        return w
    def auto(v,i):
        a=unpack(v)
        h=pow(i,-1,19)
        return pack(a[h*j%19]for j in range(19))
    def weighted(u):
        s=r=1
        for i in range(18,0,-1):
            s=mul(s,u[i])
            r=mul(r,s)
        return r
    # Pair the two opposite 37th roots and collect equal exponents.
    rows=[1]*19
    for i in range(2 if m==3 else 6):
        v=t
        for j in range(18):
            factor=1+(-v*z%p)*B+(z*z%p)*B*B
            k=pow(x,-i,19)*pow(y,-j,19)%19
            rows[k]=mul(rows[k],factor)
            v=(v*v-2)%p
        z=z*z%p
    w=weighted(rows)
    v=weighted([1]+[auto(w,pow(k,-1,19))for k in range(1,19)])
    # Long division of p^e by 19. A base-p digit step raises
    # the current value to p by the substitution T -> T^p.
    big=power(v,p//19)
    small=[1]
    large=[1]
    for j in range(18):
        small.append(mul(small[-1],v))
        large.append(mul(large[-1],big))
    e=next(i for i in range(1,19)if pow(p,i,19)==1)
    rem=1
    a=1
    for _ in range(e):
        b=mul(large[rem],small[rem*(p%19)//19])
        rem=rem*p%19
        a=mul(auto(a,p%19),b)
    assert rem==1
    v=unpack(a)
    c,num=Counter(v).most_common(1)[0]
    assert num==18
    return v.index((c+1)%p)*pow(e,-1,19)%19


def degrees(p):
    assert p%333 in (1,73)
    return tuple(symbol(p,x,y)for x,y in F19)
