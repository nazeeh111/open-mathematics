"""Two complementary reflection actions, with a larger group on correlations."""
from collections import Counter
from hashlib import sha256
from itertools import product
from pathlib import Path
import json

from classified import decode
from four import entries
from lift import check, project
import six37

E=Path(__file__).resolve().parents[1]/'evidence'
BOOK='dfbca278c11fa47fdc9fbf43055c49645e9d7c98d750a09dab07b2609fa0791c'


def margins():
    pairs=json.loads((E/'four-partners.json').read_bytes())
    for i,(_,y) in enumerate(sorted(pairs.items())):
        yield i,6,y
    for i,(_,key) in enumerate(six37.records(),6):
        v=entries(key)
        assert len(v)==13
        y=[v[0]]*37
        for k in range(36):
            y[pow(2,k,37)]=v[1+k%12]
        yield i,10,y


def possibilities(x):
    return {(p-q)//2 for p,q in product((-3,-1,1,3),repeat=2) if p+2*q==x}


def fixed_count(y,h):
    # Choose D directly on whole h-orbits, independently of both joins.
    letters=list(map(possibilities,y))
    triples=Counter({(0,0):1})
    seen=set()
    for j in range(37):
        if j in seen:
            continue
        orbit={j}
        k=j*h%37
        while k!=j:
            orbit.add(k)
            k=k*h%37
        seen.update(orbit)
        size=len(orbit)
        common=set.intersection(*(letters[t]for t in orbit))
        t=Counter()
        for (s,e),v in triples.items():
            for a in common:
                if e+size*a*a<=167:
                    t[s+size*a,e+size*a*a]+=v
        triples=t
    return sum(v for (s,e),v in triples.items() if s in (2,-4,8,-10))


def phase_rank(b):
    # Compute the homogeneous first differences from the mixed sites.
    orbits=[]
    trit={}
    for i in range(12):
        j=pow(2,i,37)
        if abs(b[(37+75*j)%111])==1:
            for k in range(3):
                trit[j]=len(orbits),k
                j=j*10%37
            orbits.append(j)
    n=len(orbits)
    assert 0 not in trit and len(trit)==3*n
    rows={}
    for d in range(1,19):
        w=[0]*(2*n)
        for i in range(111):
            l=(i+37+75*d)%111
            if abs(b[i]*b[l])!=1:
                continue
            for site,c in ((i,-1),(l,1)):
                if site%3==0:
                    continue
                h,k=trit[site%37]
                v=(site%3)*c*b[i]*b[l]
                if k==2:
                    w[2*h]-=v
                    w[2*h+1]-=v
                else:
                    w[2*h+k]+=v
        for j in range(len(w)):
            if w[j]%3:
                if j not in rows:
                    rows[j]=[(x*w[j])%3 for x in w]
                    break
                w=[(x-z*w[j])%3 for x,z in zip(w,rows[j])]
    return n,len(rows)


def source(rows):
    return ''.join(' '.join(map(str,(i,h,*v)))+'\n'for i,h,v in rows).encode()


def read():
    raw=(E/'cross-powers.json').read_bytes()
    assert sha256(raw).hexdigest()==BOOK
    return json.loads(raw)


def verify():
    data=read()
    ys=list(margins())
    inp=(E/'graph6-input.txt').read_bytes()
    assert data['input']==[sha256(z).hexdigest() for z in (source(ys),inp)]
    totals=Counter()
    assert len(ys)==len(data['margins'])==100
    for (i,h,y),record in zip(ys,data['margins']):
        j,u,n,modular,sums,energy,fixed,other=record
        assert (j,u)==(i,h) and sum(y)==1 and len(y)==37
        assert n==sum(len(possibilities(x))==2 for x in y)
        assert 2**n>=modular>=sums>=energy>=fixed==fixed_count(y,h)
        assert other==0
        totals.update({(h,k):t for k,t in enumerate(record[3:])})
    assert [[totals[h,k]for k in range(5)]for h in (6,10)]==[
        [6546274,2587755,2586345,0,0],
        [10754788,3925771,3624488,107798,0]]
    lines=inp.decode().splitlines()
    assert len(lines)==22 and len(data['phases'])==66
    counts=Counter()
    for i,line in enumerate(lines):
        a,b=map(decode,line.split())
        check(a,b)
        assert project(b,3)==[-5,3,3] and abs(b[37])==3
        assert all(b[10*j%111]==b[j]==b[260*j%111]for j in range(111))
        n,rank=phase_rank(b)
        counts[n]+=1
        assert rank==12
        size=3**(2*n-rank)
        for g in range(3):
            assert data['phases'][3*i+g]==[i,g,n,2*n-rank,size,size-1,0]
    assert counts=={8:1,9:12,10:7,11:2}
    assert sum(r[5]for r in data['phases'])==518496
    print("crossed reflections: 100 margins, 107798 fixed differences, 518496 nontrivial phase cases")


def replay(cache):
    data=read()
    ys=list(margins())
    for j in range(0,len(ys),6):
        f=cache.folder/f'cross-margin-{j}.in'
        f.write_bytes(source(ys[j:j+6]))
        for name in ('cross_margin','check_cross_margin'):
            out=cache.job(name+'-'+str(j),[cache.compile(name)],stdin=f)
            got=[[int(x)for x in t.split()[1:]]for t in out.read_text().splitlines()]
            assert got==data['margins'][j:j+6]
    for name in ('cross_phase','check_cross_phase'):
        out=cache.job(name,[cache.compile(name)],stdin=E/'graph6-input.txt')
        got=[[int(x)for x in t.split()[1:]]for t in out.read_text().splitlines()]
        assert got==[r+([0,0,0] if name=='cross_phase' else []) for r in data['phases']]


if __name__=='__main__':
    verify()
