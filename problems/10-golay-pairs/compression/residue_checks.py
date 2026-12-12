"""Finite controls for the odd-modulus proof. Uses only integer bitsets.

Form the candidate masks from the original positions and reflection.
Compute a primitive polynomial gcd over F2(x) by pseudo-division, check
the common content separately, and solve every edge parity equation at
the odd half-lengths. These checks are independent of the general proof.
"""
from collections import Counter
from functools import reduce

if not __debug__:
    raise RuntimeError("verification requires assertions enabled")


def product(a,b):
    p=0
    while b:
        p^=a<<((b&-b).bit_length()-1)
        b&=b-1
    return p


def divrem(a,b):
    assert b
    q=0
    while (k:=a.bit_length()-b.bit_length())>=0:
        q^=1<<k
        a^=b<<k
    return q,a


def gcd(a,b):
    while b:
        a,b=b,divrem(a,b)[1]
    return a


def exact(a,b):
    v,r=divrem(a,b)
    assert not r
    return v


def primitive(p):
    while p and not p[-1]:
        p.pop()
    if not p:
        return []
    z=reduce(gcd,p)
    return [exact(a,z) for a in p]


def coprime(a,b):
    if gcd(reduce(gcd,a),reduce(gcd,b))!=1:
        return False
    a,b=primitive(a[:]),primitive(b[:])
    while b:
        while len(a)>=len(b):
            c=a[-1]
            a=[product(t,b[-1]) for t in a]
            for j,t in enumerate(b,len(a)-len(b)):
                a[j]^=product(t,c)
            a=primitive(a)
        a,b=b,a
    return a==[1]


def incidence(s):
    eq={}
    for j,t in enumerate(s):
        for i in range(j):
            d=t-s[i]
            eq[d]=eq.get(d,0)^1^(2<<i)^(2<<j)
    piv={}
    for a in eq.values():
        while a>1:
            d=a.bit_length()
            if d not in piv:
                piv[d]=a
                break
            a^=piv[d]
        if a==1:
            return False
    return True


def candidates(h,r,c):
    d=2*r+1
    m=h*d+c
    fixed=[i for i in range(2*m) if (i-c)%d==r]
    full=[i for i in range(2*m) if (i-c)%d<r]
    assert len(fixed)==2*h and fixed==[2*m-1-i for i in fixed[::-1]]
    for t in range(1<<h):
        s=sorted(full+[fixed[j] if (t>>j)&1 else fixed[-1-j] for j in range(h)])
        assert len(s)==m and len(set(s+[2*m-1-i for i in s]))==2*m
        yield s


def test():
    cnt=Counter()
    yes=[]
    for h in range(1,7):
        for r in range(1,8):
            d=2*r+1
            for c in range(-r,r+1):
                m=h*d+c
                if c==0 or m<d:
                    continue
                for s in candidates(h,r,c):
                    a=[0]*(r+1)
                    b=[0]*(r+1)
                    k=2*h-(c<0)
                    for pos in s:
                        i,j=divmod(pos-c,d)
                        assert 0<=j<=r and 0<=i<=k
                        a[j]|=1<<i
                        b[r-j]|=1<<(k-i)
                    assert coprime(a,b)
                    cnt['coprime']+=1
                    cnt['empty_initial']+=not any(z&1 for z in a)
                    if m%2:
                        cnt['odd']+=1
                        if incidence(s):
                            yes.append((m,d,s))
    assert (cnt['coprime'],cnt['empty_initial'],cnt['odd'])==(7000,434,3672)
    assert [(m,d) for m,d,_ in yes]==[(5,3)]*2
    print(dict(cnt))
    for mask in yes:
        print(mask)


if __name__=='__main__':
    test()
