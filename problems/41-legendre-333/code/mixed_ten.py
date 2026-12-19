"""A common action of 10 with an H6 projection at length 111.

The table of projected pairs is checked in classified.py. This module
reconstructs all compatible short pairs independently of the choice of
first list. The integers at every terminal are evaluated directly.
"""
from collections import Counter, defaultdict
from functools import cache
from hashlib import sha256
from itertools import product
from math import prod
import json
from classified import decode
import six_lifts as six
from lift import check

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

E=six.E
BOOK='13d8fa311cb290de1b9bbcf1331c2250299fcba965a63b89e9fd8a68c66377d2'
pairs=[tuple(s.split())for s in (E/'graph6-input.txt').read_text().splitlines()]


def column(v):
    return tuple(2*int(q)-3 for q in v[-3:])


def mixed(v):
    return sum(t in '12'for t in v[:36])


@cache
def short(totals,central):
    # Here both central columns have a unique mixed class, at t=0.
    assert central[0]==1 and abs(central[1])==abs(central[2])==3
    c=((-1,1,1),(central[1]//3,)*3,(central[2]//3,)*3)
    return tuple(six.lift9(totals,c))


def preferred(a,b,h):
    def view(x,u,s):
        return min(tuple(x[(s*u*j+3*k)%9]for j in range(9)) for k in range(3))
    return min((view(a,u,1),view(b,u,s))[::1-2*h]
               for u in (1,4,7)for s in (-1,1))


@cache
def options(c,h):
    # Each central minus at depth 0 is set there by its own translation.
    # Restore all legal reversals and the common decimation, taking a
    # representative for which side h is compared first.
    buckets=defaultdict(list)
    for x,k in short((13,-15,3),(1,-3,3)):buckets[k].append(x)
    out=set()
    for y,v in short((-5,3,3),(1,c,c)):
        target=tuple((594 if not j else -74)-z for j,z in enumerate(v))
        for x in buckets[target]:
            check(x,y)
            out.add(preferred(x,y,h))
    assert len(out)==(11 if c==-3 else 0)
    return sorted(out)


def column_sizes(v,x):
    c=column(v)
    lengths=[]
    for t in range(3):
        y=x[t::3]
        assert sum(six.center(a)for a in y)==c[t]
        entries=[2*int(q)-3 for q in v[t:36:3]]
        b=sum(a<0 for a in entries)
        goals=tuple((37-a-2*int(six.center(a)<0))//6-b for a in y)
        lengths.append(six.ways(entries.count(1),entries.count(-1)).get(goals,0))
    return lengths


def inputs():
    result=[]
    assert len(pairs)==len(set(pairs))==22
    for i,(a,b) in enumerate(pairs):
        assert a[:18]==a[18:36] and all(b[j+1]==b[j+2]for j in range(0,39,3))
        assert column(a)==(1,-3,3)
        c=column(b)[1]
        assert column(b)==(1,c,c)
        h=int(mixed(a)>mixed(b)and i!=6)
        if not options(c,h):continue
        first,other=pairs[i][::1-2*h]
        n=six.phase_rank(tuple(decode(other)))
        assert n==mixed(other) and 27<=n<=32
        groups=defaultdict(list)
        for x,y in options(c,h):
            assert min(column_sizes(first,x)+column_sizes(other,y))>0
            groups[x].append(y)
        result.extend((i,h,x,ys)for x,ys in sorted(groups.items()))
    assert len(result)==164 and sum(len(z[-1])for z in result)==176
    return result


def digest(data):
    return sha256(data).hexdigest()


def line(r):
    return (' '.join(map(str,r))+'\n').encode()


def specs(j,row):
    i,h,x,ys=row
    a,b=map(decode,pairs[i][::1-2*h])
    return line([j,*x,*a]),line([j,*a,*x,*b,len(ys),*(v for y in ys for v in y)])


def validate(j,row,record):
    i,h,x,ys=row
    first,other=pairs[i][::1-2*h]
    a,b=map(decode,(first,other))
    n=six.phase_rank(tuple(b))
    stamp,sizes,visits,kept,normal,alt=record
    assert len(bytes.fromhex(stamp))==32
    assert column_sizes(first,x)==sizes and visits==prod(sizes) and 0<=kept<=visits
    assert all(int(s.split()[1])==j and s.split()[0]in ('examined','hit') for s in alt)
    hits=[s for s in alt if s.startswith('hit ')]
    taken=six.check_terminals(a,b,x,list(enumerate(ys)),hits) if hits else Counter()
    tests=[s for s in alt if s.startswith('examined ')]
    assert len(tests)==len(ys)
    groups=defaultdict(list)
    for k,(s,y)in enumerate(zip(tests,ys)):
        assert list(map(int,s.split()[1:]))==[j,k,n,kept,taken[k,0],taken[k,1],0]
        groups[tuple(map(six.center,y))].append(k)
    assert len(normal)==len(groups)
    for s,group in zip(normal,sorted(groups)):
        ids=groups[group]
        total=len(ids)*kept
        expected=[sum(taken[k,u]for k in ids)for u in (0,1)]
        assert s.startswith('results ')
        assert list(map(int,s.split()[1:]))==[j,n,21,len(ids),visits,kept,total,total,0,*expected,0]
    return [1,len(ys),visits,kept,len(ys)*kept,len(hits),sum(taken[k,1]for k in range(len(ys)))]


def read():
    raw=(E/'mixed-ten.json').read_bytes()
    assert digest(raw)==BOOK
    return json.loads(raw)


def verify():
    book=read()
    jobs=inputs()
    assert digest((json.dumps(jobs)+'\n').encode())==book['inputs']
    assert len(jobs)==len(book['jobs'])
    totals=[[0]*7 for _ in pairs]
    for j,(row,record) in enumerate(zip(jobs,book['jobs'])):
        for k,v in enumerate(validate(j,row,record)):totals[row[0]][k]+=v
    assert totals==book['totals']
    print('One H6 projection under 10',list(map(sum,zip(*totals))))


def replay(cache,ids=None):
    jobs=inputs()
    book=read()
    cos=(E/'cosines.txt').read_bytes().strip()+b'\n'
    if ids is None:ids=range(len(jobs))
    for j in ids:
        stamp,ns,visits,nkeep,primary,alternate=book['jobs'][j]
        sx,sb=specs(j,jobs[j])
        first=cache.folder/'mixed-ten-screen.in'
        first.write_bytes(cos+sx)
        for name,flags in (('six_screen',[0,1]),('check_six_screen',[1])):
            out=cache.job('mixed-'+name+'-'+str(j),[cache.compile(name),*flags],stdin=first,err=None)
            data=out.read_bytes()
            assert digest(data)==stamp
        second=cache.folder/'mixed-ten-partner.in'
        second.write_bytes(sb+data)
        for name,rows in [('six_partner',primary),('check_six_partner',alternate)]:
            out=cache.job('mixed-'+name+'-'+str(j),[cache.compile(name)],stdin=second,err=None)
            assert out.read_text().splitlines()==rows


if __name__=='__main__':verify()
