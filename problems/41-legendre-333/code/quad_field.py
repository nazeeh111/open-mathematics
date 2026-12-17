"""Arithmetic and order-nine filters for the quadratic-power tests."""
from functools import cache
from itertools import product
from math import gcd, isqrt
from pathlib import Path

from rational import primepowers, subgroup, triple_power, norm, eisenstein

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

E = Path(__file__).resolve().parents[1] / 'evidence'
S = [[[-1,-1,3],[-11,-5,17]],[[-5,3,3],[-15,3,13]],[[-5,1,5],[-13,-1,15]],[[-5,-1,7],[-15,5,11]],[[-5,-3,9],[-9,-5,15]],[[-5,-5,11],[-13,5,9]],[[-7,-3,11],[-13,7,7]],[[-9,-1,11],[-11,1,11]],[[-9,-1,11],[-7,-5,13]]]
SQ = {k*k % 37 for k in range(1, 37)}
HEX = [(x,y) for x,y in product(range(-3,4), repeat=2) if abs(x-y)<=3]


def check_rows():
    t = [(a,b,1-a-b) for a,b in product(range(-21,22,2), repeat=2)
         if a <= b <= 1-a-b <= 21]
    assert S == [[list(x),list(y)] for x,y in sorted(
        ((x,y) for x,y in product(t, repeat=2)
         if sum(i*i for i in x+y)==446 and triple_power(x)<triple_power(y)),
        key=lambda v: (triple_power(v[0]), v[1]))]


@cache
def decomposition(p,n):
    units = {x for x in range(n) if gcd(x,n)==1}
    if p==3:
        a = subgroup(3,37)
        return {x for x in units if x%37 in a}
    if p==37:
        return {x for x in units if x%(n//37)==1}
    return subgroup(p,n)


def allowed(q,n):
    for p,k in primepowers(q):
        if p in (3,37):continue
        if n-1 in decomposition(p,n):
            if k % (2 if p%37 in SQ else 4):return False
    return True


def forced(q,n):
    a = {x for x in range(n) if x%37 in SQ and x%3}
    for p,_ in primepowers(q):
        a &= decomposition(p,n)
    return sorted(a)


def norms(r,b):
    return [(a*a-37*b*b)//4 for a in (r,334-r)]


def bs(r):
    return range(1 if r%2 else 2, isqrt((min(r,334-r)**2-1)//37)+1, 2)


def square(x):
    return isqrt(x)**2==x


def pairs(t):
    return tuple((k-t[2])//2 for k in t[:2])


def N(v):
    x,y=v
    return x*x-x*y+y*y


def centers(s,h,t):
    r,p=pairs(s)
    return [(a,b) for a,b in HEX if (a-r)%h==(b-p)%h==(N((a,b))-t)%h==0]


def expand(w):
    d=len(w)-1
    a=[w[-1]]*37
    for k in range(36):a[pow(2,k,37)]=w[k%d]
    return a


def verify_mixed(w,r,b,t):
    u=expand(w)
    if sum(map(N,u))!=t:return False
    for d in range(1,37):
        x=y=0
        for j,(a,c) in enumerate(u):
            f,g=u[(j+d)%37]
            x+=a*f+c*g-a*g
            y+=c*f-a*g
        if y or 2*x!=2*t-r+(b if d in SQ else -b):return False
    return True


@cache
def short(s,h,t,r,b):
    # At most four noncentral orbits. Compute the last letter by subtraction.
    d=36//h
    assert d<=4
    x,y=pairs(s)
    for u,v in centers(s,h,t):
        z=(t-N((u,v)))//h
        letters=[a for a in HEX if N(a)<=z]
        for pre in product(letters,repeat=d-1):
            w=((x-u)//h-sum(a for a,c in pre),(y-v)//h-sum(c for a,c in pre))
            if w not in letters or sum(map(N,pre))+N(w)!=z:continue
            if verify_mixed(pre+(w,(u,v)),r,b,t):return True
    return False


def projected():
    check_rows()
    stages=[0]*5
    out=[]
    for j,seq in enumerate(S):
        p=[triple_power(s) for s in seq]
        for r in range(1,334):
            if (r-2*p[0])%37:continue
            R=(r,334-r)
            t=[(18*a+e)//37 for a,e in zip(R,p)]
            assert sum(t)==167
            for b in bs(r):
                q=norms(r,b)
                stages[0]+=1
                if not all(allowed(z,111) for z in q):continue
                stages[1]+=1
                g=[forced(z,111) for z in q]
                if any(any(u%3==2 for u in G) and not square(v) and not square(3*v)
                       for G,v in zip(g,p)):continue
                stages[2]+=1
                h=[sum(u%3==1 for u in G) for G in g]
                if not all(centers(*u) for u in zip(seq,h,t)):continue
                stages[3]+=1
                if any(h[k]>=9 and not short(tuple(seq[k]),h[k],t[k],R[k],b)
                       for k in range(2)):continue
                stages[4]+=1
                out.append((j,r,b,h,t))
    assert stages==[538,221,167,48,15]
    print('Quadratic at 111',stages)
    return out


def mixed_jobs():
    import power
    power.symbols()
    assert power.nonzero(593)
    data=projected()
    jobs=[]
    for l,(j,r,b,h,t) in enumerate(data):
        assert j!=8 or data[l-1][1:]==data[l][1:] and S[7][0]==S[8][0]
        if j==8:continue
        for i in range(2):
            if i and l not in (2,9,11,12):continue
            a=334-r if i else r
            d=h[i]
            if d<3:
                q=(a*a-37*b*b)//4
                weak=[(p,k) for p,k in primepowers(q) if 10 not in decomposition(p,111)]
                assert weak in ([(73,1)], [(593,1)])
                assert d==(2 if weak[0][0]==73 else 1)
                d*=3
            jobs.append((l,j,i,a,b,d,t[i],*pairs(S[j][i])))
    return sorted(jobs,key=lambda x: (x[6]*36//x[5]))


def primitive():
    stages=[0]*6
    out=[]
    for M in range(56,87):
        for L in range(1,167):
            R,u=divmod(37*M-L,18)
            if u or not 1<=R<=167:continue
            for h in (-1,0,1):
                q9=[norm(L,h),norm(167-L,-h)]
                if min(L,167-L)<=37*abs(h) or min(q9)<=0:continue
                if not all(eisenstein(n) for n in q9):continue
                for b in bs(R):
                    q=norms(R,b)
                    stages[0]+=1
                    if not all(allowed(n,333) for n in q):continue
                    stages[1]+=1
                    if b%3==0 and (R%3==0 or (334-R)%3==0):continue
                    stages[2]+=1
                    g=[forced(n,333) for n in q]
                    if any(112 in G or m%len({x%37 for x in G})>3
                           for m,G in zip((M,167-M),g)):continue
                    stages[3]+=1
                    if any((h and x%9 not in (1,8)) or (x%3==2 and not square(w))
                           for G,w in zip(g,q9) for x in G):continue
                    stages[4]+=1
                    if len(set(g[0])&set(g[1]))>3:continue
                    stages[5]+=1
                    out.append((M,L,h,R,b,q,g))
    assert stages==[435,191,139,64,44,43]
    print('Quadratic at 333',stages)
    return out


def add(a,b):
    return a[0]+b[0],a[1]+b[1]


def times(a,b):
    x,y=a;u,v=b
    return x*u-y*v,x*v+y*u-y*v


def star(a):
    return a[0]-a[1],-a[1]


def cross(t):
    u,v,w=t
    return add(add(times(star(u),v),times(star(v),w)),
               times((-1,-1),times(star(w),u)))


@cache
def triples(L,h):
    # The multiset of squared lengths is partitioned first.
    vals=[[] for _ in range(L+1)]
    k=isqrt(4*L//3)
    for a in product(range(-k,k+1),repeat=2):
        if N(a)<=L:vals[N(a)].append(a)
    out=[]
    for x in range(L+1):
        if not vals[x]:continue
        for y in range(L+1-x):
            if not vals[y] or not vals[L-x-y]:continue
            for t in product(vals[x],vals[y],vals[L-x-y]):
                if cross(t)==(37*h,0):out.append(t)
    assert len(out)==len(set(out))
    return tuple(out)


def ray_possible(u):
    def value(t):
        r=pow(16,t,37)
        z=sum((x+y*r**3)*r**j for j,(x,y) in enumerate(u))
        return pow(z,18,37)
    return any(not value(i) for i in (1,2,4,5,7,8)) or all(
        value(t)==value(4*t) for t in (1,2,4,5,7,8))


def symbol_test(q):
    for p,_ in primepowers(q):
        if p==3 or p%9 in (2,4,5,7):continue
        if p%9==8 and p%37 in SQ:continue
        return False
    return True


def short_jobs():
    out=[]
    for M,L,h,R,b,q,g in primitive():
        if h:
            if any(symbol_test(n) and not any(map(ray_possible,triples(j,k)))
                   for j,k,n in ((L,h,q[0]),(167-L,-h,q[1]))):continue
            assert (M,L,h,R,b)==(68,104,1,134,8)
        else:
            pure=[sum(v%9==1 for v in G) for G in g]
            if any(3<l<(d-1)**2 for l,d in zip((L,167-L),pure)):continue
            if R==167 and b==15:
                i=int(L!=28)
                assert 73 in g[i] and (167-L if i else L)==28
                assert not any(N(u)%2 for t in triples(28,0) for u in t)
                continue
        if R==167 and M>167-M:continue
        out.append((M,L,h,R,b,q,g))
    return out


if __name__=='__main__':
    for row in mixed_jobs():print(*row)
    for row in short_jobs():print(row)
