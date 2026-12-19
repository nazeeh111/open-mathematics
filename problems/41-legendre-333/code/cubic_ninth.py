"""The pure ninth field. Relative norm test and the order-nine orbit calculation."""
from collections import Counter, defaultdict
from functools import cache
from itertools import product

from cubic_arithmetic import N, ZERO, J, ROOTS, LETTERS, add, times, star, mass, cross, cubic, factors
from cubic_symbols import subgroup
if not __debug__:
    raise SystemExit('Run with assertions enabled.')


def eval_eta(a,u,p):
    return sum(x*pow(u,k,p) for k,x in enumerate(a))%p


def vector(w):
    return tuple(x for t in zip(*w)for x in t)


def div37(z):
    out=[]
    for u in (16,pow(16,2,37),pow(16,4,37)):
        assert pow(u,9,37)==1 and pow(u,3,37)!=1
        out.append(eval_eta(z,u,37)*pow(eval_eta(z,pow(u,-1,37),37),-1,37)%37)
    return tuple(out)


def exp37(z,k):
    return tuple(pow(v,k,37)for v in z)


def mul37(a,b):
    return tuple(x*y%37 for x,y in zip(a,b))


UNITS={tuple(sign*pow(u,k,37)%37 for u in (16,16**2,16**4))
       for k in range(9)for sign in (-1,1)}
assert len(UNITS)==18


@cache
def primitive(p,d):
    v=next(x for u in range(2,p) if pow(x:=pow(u,(p-1)//d,p),d//3,p)!=1)
    assert pow(v,d,p)==1
    return v


def places(p,e,t,W):
    # One member of each conjugate pair with positive valuation.
    if p%9!=1:
        assert p%9 in (4,7) and not e%3
        return [(primitive(p,3),e//3)]
    x,y=W
    r=primitive(p,9)
    q=p**(e+1)
    for _ in range(e.bit_length()+1):
        r=r*(1-(pow(r,9,q)-1)*pow(9,-1,q))%q
    assert pow(r,9,q)==1
    out=[]
    for u in (r,pow(r,2,q),pow(r,4,q)):
        a=(t+x*(u+pow(u,-1,q))+y*(pow(u,4,q)+pow(u,-4,q)))%q
        assert a
        if not a%p:
            v=0
            while not a%p:
                v+=1
                a//=p
            out.append((u%p,v))
    assert sum(n for u,n in out)==e
    return out


def ratio(p,r,gen):
    a=gen(p,r)
    if p%9==1:
        assert len(a)==6 and eval_eta(a,r,p)==0
        t=tuple(zip(a[:3],a[3:]))
        assert cubic(mass(t),cross(t))==p
    else:
        assert len(a)==6 and all(a[i]==0 for i in (1,2,4,5))
        x,y=a[0],a[3]
        assert not (x+y*r)%p and N((x,y))==p
    return div37(a)


def ray(row,gen):
    assert row.g==9 and 10 in row.G and row.q%37
    H=6 if 73 in row.G else 3
    d=36//H
    target=set()
    for w,c in row.possibilities():
        z=exp37(div37(vector(w)),d//2)
        target.update(mul37(u,z)for u in UNITS)
    assert target
    uncertain=False
    sets=[]
    for p,v in factors(row.q):
        if p==3:continue
        need=46 not in subgroup(p,46)
        if p%3==2:
            uncertain|=need
            continue
        a=1 if p%9==1 else 3
        f=next(i for i in range(1,d+1) if pow(p,a*i*H,37)==1)
        assert d%f==0
        for r,e in places(p,v,row.t,row.W):
            R=ratio(p,r,gen)
            sets.append([(exp37(R,m-d*e//2),need and 0<m<d*e)
                         for m in range(0,d*e+1,f)])
    admitted=0
    for choice in product(*sets):
        z=(1,1,1)
        for u,k in choice:z=mul37(z,u)
        if z in target:
            if uncertain or any(k for u,k in choice):return 'open'
            admitted+=1
    return 'nine' if admitted else 'impossible'


def sum_E(xs):
    a=b=0
    for x,y in xs:
        a+=x
        b+=y
    return a,b


def correlation(x,y,d):
    return sum_E(times(star(x[i]),y[(i+d)%37])for i in range(37))


@cache
def axis(u,c):
    out=[]
    for v in product(LETTERS,repeat=4):
        a,b=sum_E(v)
        if (c[0]+9*a,c[1]+9*b)!=u:continue
        y=(c,)+tuple(v[J[j]%4]for j in range(1,37))
        out.append(((mass(v),*correlation(y,y,1),*correlation(y,y,2)),y))
    return out


def trial9(row,u,c):
    sets=[axis(w,x)for w,x in zip(u,c)]
    n=(row.M-mass(c))//9
    assert 9*n+mass(c)==row.M
    target=(n,row.M-row.t,0,row.M-row.t,0)
    index=defaultdict(list)
    for key,z in sets[2]:index[key].append(z)
    matched=0
    words=[]
    for (t,x),(s,y)in product(*sets[:2]):
        need=tuple(a-b-d for a,b,d in zip(target,t,s))
        for z in index.get(need,()):
            matched+=1
            for d in (0,1,2,4,8):
                h=sum_E((correlation(x,y,d),correlation(y,z,d),
                         times(ROOTS[2],correlation(z,x,d))))
                if h!=(row.h if d else add(row.h,row.W)):break
            else:
                for d in range(37):
                    assert sum_E(correlation(v,v,d)for v in (x,y,z))==(row.M if not d else row.M-row.t,0)
                    assert sum_E((correlation(x,y,d),correlation(y,z,d),
                                  times(ROOTS[2],correlation(z,x,d))))==(row.h if d else add(row.h,row.W))
                words.append((x,y,z))
    return [*map(len,sets),matched,len(words)]


def test9(row):
    assert row.g==9 and 10 in row.G
    options=row.enlarge(46).possibilities()
    return [trial9(row,w,c)for w,centers in options for c in centers]
