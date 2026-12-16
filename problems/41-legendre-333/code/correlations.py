"""Classify length-37 words with H3 on their correlations only."""
from collections import Counter
from functools import cache
from hashlib import sha256
from math import gcd
import json
from three_partner import E,expand,bound,affine3,UNITS
from four import corr
if not __debug__:
    raise SystemExit('Disable Python optimization.')
BOOK='cdb813e0eb2c682e64079cdd2183202e42a0856ba07cc0a62d0c09bde7398eb7'


def read():
    data=(E/'correlations.json').read_bytes()
    assert sha256(data).hexdigest()==BOOK
    return json.loads(data)


def rotate(t,d):
    return tuple(t[i*d%37]for i in range(37))


def oriented(t,i):
    return (t[0],*t[i+1:],*t[1:i+1])


def least(t):
    return min(oriented(t,i)for i in range(6))


def row(line):
    r=list(map(int,line.split()))
    u=r[:6]
    a=(r[6]-9,*(x-9 for x in u))
    b=(153-r[6],*(-14-x for x in u))
    i=7
    ps=r[i+1:i+1+r[i]]
    i+=1+r[i]
    qs=r[i+1:]
    assert len(qs)==r[i]
    assert line==' '.join(map(str,r))
    return a,ps,b,qs


def catalog(book):
    blocks=book['levels']
    assert len(blocks)==13
    targets={}
    jobs=[]
    possible=set()
    for i,part in enumerate(blocks):
        values=part[-1].split()
        assert values[:2]==['done',str(i)]
        data=list(map(int,values[2:]))
        assert len(data)==12 and data[-1]==len(part)-1
        records=[]
        for line in part[:-1]:
            a,ps,b,qs=row(line)
            assert a[0]==6*i and sum(expand(a))==sum(expand(b))==-342
            assert least(a)==a
            assert a not in possible
            possible.add(a)
            for w,p in [(a,ps),(b,qs)]:
                assert targets.setdefault(least(w),p)==p
            if i<12 or a<=least(b):jobs.append((i,a,b))
            records.append(line)
        assert records==sorted(records)
    for i,a,b in jobs:
        if i==12:assert least(b)in possible
    total=list(map(sum,zip(*(list(map(int,p[-1].split()[2:]))for p in blocks))))
    assert total==[109931538,659584453,6582970,6582421,2554702,127015,
                   38205,38205,38202,14027,841,285]
    assert len(jobs)==251 and len(targets)==474
    assert len(book['vectors'])==len(targets)
    assert {tuple(k):ps for k,ps,ys in book['vectors']}==targets
    return jobs


def partners(book):
    out={}
    for k,ps,ys in book['vectors']:
        assert tuple(k)==least(k)
        t=expand(k)
        assert len(ys)==bound(t,ps)
        assert sorted(set(map(tuple,ys)))==list(map(tuple,ys))
        for y in ys:
            assert len(y)==37 and all(type(v)is int and v%2 for v in y)
            assert sum(y)==1 and sum(i*v for i,v in enumerate(y))%37==0
            assert corr(y)==[37+4*v for v in t]
            assert all(tuple(y)<rotate(y,h)for h in UNITS if h!=1)
        good=[y for y in ys if max(map(abs,y))<=9]
        for i in range(6):
            key=oriented(k,i)
            assert key not in out
            out[key]=[rotate(y,2**i)for y in good]
    return out


def folded(y):
    return min(y,(y[0],*y[:0:-1]))


def canonical(x,y):
    # Undo both index reversals and row exchange at every decimation.
    return min(tuple(sorted([folded(rotate(x,k)),folded(rotate(y,k))]))
               for k in range(1,37))


def verify():
    book=read()
    jobs=catalog(book)
    words=partners(book)
    assert sum(len(v)for k,p,v in book['vectors'])==809
    actual=swapped=singles=0
    by=Counter()
    seen=set()
    for i,a,b in jobs:
        left,right=words[a],words[b]
        if not left or not right:continue
        actual+=1
        same=least(b)==a
        m=len(left)
        if same:
            assert i==12 and oriented(b,3)==a and m==len(right)
            assert {min(rotate(x,8*u)for u in UNITS)for x in left}=={
                   min(rotate(y,u)for u in UNITS)for y in right}
            swapped+=1
            singles+=m
        local=set()
        for x in left:
            assert not affine3(x)
            for y in right:
                assert not affine3(y)
                for h in (1,10,26):
                    z=rotate(y,h)
                    assert all(u+v==668*(d==0)-18
                               for d,(u,v)in enumerate(zip(corr(x),corr(z))))
                    local.add(canonical(x,z))
        assert len(local)==((3*m*m+m)//2 if same else 3*m*len(right))
        assert not (seen&local)
        seen.update(local)
        by[i]+=len(local)
    assert (actual,swapped,singles)==(145,25,55)
    assert len(seen)==2063
    assert [by[i]for i in range(13)]==[0,0,0,0,12,6,72,138,156,348,291,498,542]
    print('symmetric correlations only',len(seen),'classes, total',len(seen)+1838234)


@cache
def budget(n,s,q):
    if not n:return int(s==0)
    if s*s>n*q:return 0
    return sum(budget(n-1,s-i,q-i*i)for i in range(-34,35)if i*i<=q)


def sizes(k):
    # Coefficients and Burnside count before testing the two powers.
    s=-3-k
    q=244+149*k-6*k*k
    def fixed(d):
        j=6//d
        return 0 if s%j else budget(d,s//j,q//j)
    n=sum(fixed(gcd(i,6))for i in range(6))
    assert n%6==0
    return [n//6,fixed(6)]


def replay(cache):
    import check_three_words
    book=read()
    for i,lines in enumerate(book['levels']):
        assert sizes(i)==list(map(int,lines[-1].split()[2:4]))
        for program in ('correlations','check_correlations'):
            f=cache.job(program+'-'+str(i),[cache.compile(program),i],stdin=E/'cosines.txt')
            s=f.read_text().splitlines()
            assert sorted(s[:-1])+s[-1:]==lines
    for k,ps,ys in book['vectors']:
        assert check_three_words.bound(expand(k),ps)==len(ys)


if __name__=='__main__':verify()
