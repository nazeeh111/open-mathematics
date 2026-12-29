"""Verify the exceptional short spectra starting with the disagreement sites."""
from collections import Counter
from functools import cache
from itertools import product
import margins
from ninth import words
from weak import profiles
if not __debug__:raise RuntimeError('Enable assertions.')


def energy(v):return sum(x*x for x in v)


def mass(v):return sum(map(abs,v))


@cache
def triples(t,steps):
    if steps is None:
        return [((i,j,t-i-j),mass((i,j,t-i-j)))for i,j in product(range(-4,5),repeat=2)
                if abs(t-i-j)<=4]
    out=[]
    a,b,c=steps
    for i,j in product(range(-16-a,18,2),range(-16-b,18,2)):
        v=i,j,t-i-j
        e=energy(v)
        if e<=297 and v[2]%2==c:out.append((v,e))
    return out


def interleave(a,b,c):return tuple(j for t in zip(a,b,c) for j in t)


def row_pairs(v,u):
    L=[triples(t,tuple(1-r%2 for r in v[i::3])) for i,t in enumerate(u)]
    wanted=list(map(int,margins.ac(v)))
    target=297-wanted[0]
    C={}
    for w,n in L[2]:C.setdefault(n,[]).append(w)
    for (a,m),(b,n) in product(*L[:2]):
        for c in C.get(target-m-n,()):
            y=interleave(a,b,c)
            if all(wanted[d]+sum(y[i]*y[i-d]for i in range(9))==-37 for d in (1,2,3,4)):
                yield y


def verify():
    prescribed=set(words())
    retained=set()
    stats=Counter()
    seen=Counter()
    for v,U in profiles().items():
        for (a,A),(b,B),(c,C) in product(*(triples(u,None)for u in v)):
            if A+B+C>8:continue
            x=interleave(a,b,c)
            stats['inputs']+=1
            h=margins.ac(x)
            if h[1]!=h[2] or h[1]!=h[4]:continue
            stats['rational']+=1
            seen[h[0]-h[3]]+=1
            for u in U:
                for y in row_pairs(x,u):
                    assert all((g+t)%2 for g,t in zip(x,y))
                    assert mass(x)==8 and x.count(0)==1 and x.index(0)%3==1
                    stats['survivors']+=1
                    j=(x.index(0)-7)%9
                    assert j%3==0
                    r=x[j:]+x[:j],y[j:]+y[:j]
                    assert r in prescribed
                    retained.add(r)
    assert retained==prescribed and stats['survivors']==24
    print('Sorted row totals of the half-difference',dict(stats))
    print('Rational ninth-root powers before testing the second word',dict(sorted(seen.items())))
    print('Representatives after translation',len(retained))


if __name__=='__main__':verify()
