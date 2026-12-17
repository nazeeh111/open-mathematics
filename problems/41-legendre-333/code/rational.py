"""Irrational squared Fourier magnitudes at conductors 111 and 333."""
from itertools import product
from math import isqrt

if not __debug__:
    raise SystemExit('Run with assertions enabled.')


def primepowers(n):
    assert n>=1
    p=2
    while p*p<=n:
        k=0
        while n%p==0:
            n//=p
            k+=1
        if k:
            yield p,k
        p+=1
    if n>1:
        yield n,1


def subgroup(p,n):
    s=set()
    x=1
    while x not in s:
        s.add(x)
        x=x*p%n
    assert x==1
    return s


def j_group(t):
    # Pure j-coordinate part of the intersection of decomposition groups.
    H=set(range(1,37))
    for p,k in primepowers(t):
        if p==37:continue
        if p==3:
            H&=subgroup(3,37)
        else:
            H&={v%37 for v in subgroup(p,111)if v%3==1}
    return H


def triple_power(s):
    return (3*sum(x*x for x in s)-1)//8


def centers(s,h):
    r,p=[(x-s[2])//2 for x in s[:2]]
    return [(a,b)for a,b in product(range(-3,4),repeat=2)
            if abs(a-b)<=3 and (r-a)%h==0 and (p-b)%h==0]


def perfect():
    # Coefficients are constant on 2^k H4 and on {0}.
    classes=[9]*37
    for i in range(36):
        classes[pow(2,i,37)]=i%9
    assert len(subgroup(3,37))==18
    assert j_group(43)==subgroup(6,37)
    assert centers((-5,-3,9),4)==[(-3,-2),(1,-2),(1,2)]
    for c in (0,1):
        letters=[(r,p,r*r-r*p+p*p)for r,p in product(range(-3,4),repeat=2)
                 if abs(r-p)<=3 and (r+p)%3==c]
        v=[(1,-2)]*10
        def put(i,a,b,e):
            if i==9:
                if (a,b,e)!=(0,0,0):
                    return 0
                r,p=zip(*(v[j]for j in classes))
                assert any(sum(r[l]*(r[l+k]-p[l+k])+p[l]*p[l+k]for l in range(37))
                           for k in range(-1,-19,-1))
                return 1
            total=0
            for r,p,w in letters:
                if w+(8-i)*c>e:continue
                v[i]=(r,p)
                total+=put(i+1,a-r,b-p,e-w)
            return total
        assert put(0,-2,-1,9)==1260


def projected():
    L=[(a,b,1-a-b)for a,b in product(range(-21,22,2),repeat=2)
       if a<=b<=1-a-b<=21]
    pairs=sorted(((s,r)for s,r in product(L,repeat=2)
                  if triple_power(s)+triple_power(r)==167 and triple_power(s)<84),
                 key=lambda pair:(triple_power(pair[0]),pair[1]))
    assert len(pairs)==9
    got=[];counts=[]
    for s,r in pairs:
        p=triple_power(s)
        cases=[t for t in range(1,167)if (p-t)%37==0]
        counts.append(len(cases))
        for t in cases:
            h=len(j_group(t));k=len(j_group(167-t))
            if centers(s,h) and centers(r,k):got.append((p,t,h,k))
    assert counts==[5,5,4,4,5,4,4,5,5]
    assert got==[(43,43,4,2),(64,101,3,3),(64,138,6,6)]
    assert pow(101,3,111)==110 and 167-138==29 and 29%3==2
    assert all(isqrt(n)**2!=n for n in (103,309))
    perfect()
    print("rational at 111",sum(counts),got,"two sets of 1260 ruled out")


def norm(L,h):
    return L**3-3*37**2*h*h*L-37**3*h


def eisenstein(n):
    return all(p%3!=2 or k%2==0 for p,k in primepowers(n))


def primitive():
    # Work directly in the real basis, allowing all arithmetic conjugates.
    s=set()
    for M in range(56,112):
        for L in range(1,167):
            t,k=divmod(37*M-L,36)
            if k or not 1<=t<=83 or t%3!=1:continue
            for h in (0,1,-1):
                H=167-L
                a=norm(L,h);b=norm(H,-h)
                if min(a,b)<=0 or min(L,H)**2<=37**2*h*h:continue
                if eisenstein(a)and eisenstein(b):
                    s.add((t,167-t,M,L,h,a,b))
    small=sorted(t[:5]for t in s)
    assert small==[(55,112,56,92,1),(64,103,64,64,0),
                   (67,100,67,67,0),(67,100,68,104,1),
                   (70,97,71,107,1),(73,94,74,110,1),(76,91,76,76,0)]
    assert pow(3,9,37)==36 and pow(11,3,333)==332
    assert pow(2,23,333)==5 and subgroup(2,333)==subgroup(5,333)
    assert pow(19,30,333)==pow(2,6,333)==64
    for M,g in [(64,2),(100,2),(99,2),(76,64)]:
        assert M%len(subgroup(g,37))>3
    assert 97%9==7 and 47**2%333==211 and 211%9==4
    assert 211 not in subgroup(2,333)and pow(211,3,333)==1
    print('rational at 333',small)

def reduce(poly,b):
    while poly.bit_length()>=b.bit_length():
        poly^=b<<(poly.bit_length()-b.bit_length())
    return poly


def multiply(a,b,m):
    v=0
    while b:
        if b&1:v^=a
        a<<=1
        b>>=1
    return reduce(v,m)


def power(a,n,m):
    r=1
    while n:
        if n&1:r=multiply(r,a,m)
        a=multiply(a,a,m)
        n>>=1
    return r


def symbol():
    # Coefficient of degree j stored in bit j.
    p=0x1128331283
    assert len(subgroup(2,333))==36 and p.bit_length()==37
    assert reduce(sum(1<<(9*i)for i in range(37)),p)==0
    assert reduce(1+(1<<111)+(1<<222),p)==0
    fac=[]
    for k in range(6):
        x=power(2,pow(38,k,333),p)
        g=[1]
        for j in range(36):
            g.append(0)
            for l in range(j+1,0,-1):
                g[l]^=multiply(x,g[l-1],p)
            x=multiply(x,x,p)
        assert set(g)=={0,1}
        fac.append(sum(q<<j for j,q in enumerate(g)))
    assert len(set(fac))==6 and fac[3]==p
    q=(1<<43)-1
    a=1
    for i,v in enumerate(fac):
        a=multiply(a,power(v,pow(7,-i,43),q),q)
    h=1
    for i in range(1,43):
        z=reduce(sum(1<<(j*i%43)for j in range(42)if a>>j&1),q)
        h=multiply(h,power(z,pow(i,-1,43),q),q)
    assert h==0x20133a0e085
    assert len(subgroup(2,43))==14 and power(h,(2**14-1)//43,q)==1<<30
    assert 18*30%43==24 and pow(2,252,43)==1
    sol=[(a,b,c)for a,b,c in product(range(-1,2),repeat=3)
         if (a+7*b+6*c)%43==0 and a+c-b==0]
    assert sol==[(0,0,0)]
    print('binary factors',*(hex(x)for x in fac),'symbol 30, 24, only zero divisor')


def verify():
    projected()
    primitive()
    symbol()


if __name__=='__main__':
    verify()
