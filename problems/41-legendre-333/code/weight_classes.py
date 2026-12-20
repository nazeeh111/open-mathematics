"""Sharp residue counts with order three on the correlations."""
from collections import Counter,defaultdict
from functools import cache
from itertools import combinations,product
import correlations as C
import three_partner as P

if not __debug__:
    raise SystemExit('Run with assertions enabled.')


def count(v):return sum(a%3!=0 for a in v)


def expand(v):
    return (v[0],*(v[1+P.CL[j]] for j in range(1,37)))


def six(x):
    return tuple(sum(a*x[(j+d)%37]for j,a in enumerate(x))for d in (1,2,4,8,16,32))


def patterns():
    words=[defaultdict(list)for _ in range(5)]
    for m,d in enumerate(words):
        for js in combinations(range(1,13),m):
            for b in product((-1,1),repeat=m):
                t=[1]+[0]*12
                for i,v in zip(js,b):t[i]=v
                d[tuple(y%3 for y in six(expand(t)))].append(tuple(t))
    classes=set()
    hits=Counter()
    for m in range(5):
        for n in range(5-m):
            for k,u in words[m].items():
                v=words[n].get(tuple(-t%3 for t in k),[])
                for x,y in product(u,v):
                    hits[m,n]+=1
                    if m+n:
                        a,b=C.canonical(expand(x),expand(y))
                        classes.add((collapse(a),collapse(b)))
    assert hits=={(0,0):1,(1,3):48,(3,1):48,(2,2):54}
    assert len(classes)==4
    return sorted(classes)


def collapse(a):
    v=tuple([a[0]]+[a[pow(2,i,37)]for i in range(12)])
    assert a==expand(v)
    return v


@cache
def complete(t,h,j):
    z=[i+1 for i,x in enumerate(t[1:])if not x]
    a=[h,*t[1:]]
    if j:a[j]*=-5
    d=defaultdict(list)
    want=(1-h)//3-sum(a[1:])
    for q in product((-3,3),repeat=len(z)):
        if sum(q)!=want:continue
        for i,b in zip(z,q):a[i]=b
        r=expand(a)
        assert sum(r)==1
        d[six(r)].append(r)
    return d


def both():
    taken=set()
    for x,y in patterns():
        change=[(7,7,0,0)]
        for h,k in [(-5,1),(1,-5)]:
            change.extend((h,k,i,0)for i in range(1,13)if x[i])
            change.extend((h,k,0,i)for i in range(1,13)if y[i])
        assert len(change)==9
        for h,k,i,j in change:
            a=complete(x,h,i)
            b=complete(y,k,j)
            for key,left in a.items():
                right=b.get(tuple(-18-v for v in key),[])
                for f,g in product(left,right):
                    assert all(u+v==668*(d==0)-18 for d,(u,v)in enumerate(zip(C.corr(f),C.corr(g))))
                    taken.add(C.canonical(f,g))
    assert len(taken)==2
    assert all(x[0]==y[0]==7 for x,y in taken)
    return taken


def one():
    weights=Counter()
    for _,_,xs,ys in P.read()['data']:
        good=[count(y)for y in ys if max(map(abs,y))<=9]
        for x in xs:
            a=P.entries(x)
            w=3*count(a[:12])+count(a[12:])
            for b in good:weights[w+b]+=1
    assert sum(weights.values())==60439 and min(weights)==26 and weights[26]==3


def neither():
    book=C.read()
    by={}
    for k,primes,v in book['vectors']:
        by[tuple(k)]=[w for w in v if max(map(abs,w))<=9]
    weights=Counter()
    for i,a,b in C.catalog(book):
        left=by[C.least(a)]
        right=by[C.least(b)]
        if not left or not right:continue
        if C.least(a)==C.least(b):
            assert i==12
            for j,x in enumerate(left):
                weights[2*count(x)]+=2
                for y in left[:j]:weights[count(x)+count(y)]+=3
        else:
            for x,y in product(left,right):weights[count(x)+count(y)]+=3
    assert sum(weights.values())==2063 and min(weights)==38 and weights[38]==10


def verify():
    r=both()
    print('Two length-37 words with order three, weight 14',
          [(collapse(x),collapse(y))for x,y in sorted(r)])
    one()
    neither()
    print('Minimum combined residue weights beyond two',[(14,2),(26,3),(38,10)])


if __name__=='__main__':verify()
