"""Check coverage and replay both searches. For the full modes set SEPARATION_CACHE.

The cache is optional. It stores the output of each successful interval under
a digest of code and arguments. A clean --full run regenerates both searches.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from math import comb
from itertools import product
import json
from runtime import run, where


def choices(k):
    # Count all labelled inputs, with repetitions within each sign.
    m,n = (k+1)//2,k//2
    return sum(comb(37,j)*comb(m-1,j-1)*comb(36-j+n,n)
               for j in range(1,m+1))


def affine_count(k):
    # Burnside count independent of the double-coset generation.
    a,b = (k+1)//2,k//2
    total=0
    for u in range(1,37):
        h=next(i for i in range(1,37) if pow(u,i,37)==1)
        R=[[0]*(b+1) for i in range(a+1)]
        R[0][0]=1
        for size in [1]+[h]*(36//h):
            T=[w[:] for w in R]
            for i,j in product(range(a+1),range(b+1)):
                T[i][j]+=sum(R[i-s][j] for s in range(size,i+1,size))
                T[i][j]+=sum(R[i][j-s] for s in range(size,j+1,size))
            R=T
        total+=R[a][b]*(1 if h==1 else 37)
        if a==b and h%2==0:
            t=[1]+[0]*a
            for _ in range(36//h):
                t=[v+2*sum(t[j-s] for s in range(h//2,j+1,h//2))
                   for j,v in enumerate(t)]
            total+=37*t[a]
    n,r=divmod(total,1332*(2 if a==b else 1))
    assert r==0
    return n


def one_sign(k):
    # Orbits of a single multiset on the line with 0 distinguished.
    n=(k+1)//2
    total=0
    for t in range(1,37):
        h=next(i for i in range(1,37) if pow(t,i,37)==1)
        total+=sum(comb(j+36//h-1,j) for j in range(n//h+1))
    assert total%36==0
    return total//36


def plan():
    for k in range(1,11):
        n=[1,1,2,9,76,570][(k+1)//2]
        cuts=[0,n] if k not in (3,9,10) else [0,*range(1,n,24),n]
        for a,b in zip(cuts,cuts[1:]):
            yield 'split',k,a,b
        n=one_sign(k)
        cuts=[*range(0,n,900),n] if k>=9 else [0,n]
        for a,b in zip(cuts,cuts[1:]):
            yield 'quadratic',k,a,b


def key(k,mode,origin,indices):
    assert k==len(indices) and mode in (2,3)
    cut=(k+1)//2
    left,right=indices[:cut],indices[cut:]
    assert not set(left)&set(right) and all(0<=u<37 for u in indices)
    copies=[]
    for s in range(1,37):
        def part(v):
            return tuple(sorted(s*(t+origin)%37 for t in v))
        a,b=part(left),part(right)
        copies.append(a+b)
        if k%2==0:
            copies.append(b+a)
    return k,mode,min(copies)


def parse(spec,raw):
    name,k,a,b=spec
    *items,tail=raw.splitlines()
    tag,*nums=tail.split()
    v=list(map(int,nums))
    assert min(v)>=0 and tuple(v[:3])==(k,a,b)
    assert tag==('done' if name=='split' else 'checked')
    if name=='split':
        assert len(v)==13 and b<=v[3]
        assert v[-4]+v[-1]==len(items)
        assert v[-6]>=v[-5]>=v[-4] and v[-3]>=v[-2]>=v[-1]
    else:
        assert len(v)==12 and v[3]==one_sign(k) and b<=v[3]
        assert v[-2]+v[-1]==len(items)
        assert v[-6]>=v[-4]>=v[-2] and v[-5]>=v[-3]>=v[-1]
    marks=[]
    for item in items:
        word,*fields=item.split()
        assert word==('case' if name=='split' else 'left')
        z,h,c,*u=map(int,fields)
        assert z==k and (0<=c<37 if name=='split' else 0<c<=72)
        marks.append(key(k,h,c if name=='split' else 0,u))
    return v,marks


def read(book):
    entries=json.loads(book.read_text())
    specs=list(plan())
    assert len(entries)==len(specs)==len(set(specs))
    bins={n:[] for n in ('split','quadratic')}
    d={}
    for job,record in zip(specs,entries):
        name,k,a,b=job
        assert record[0]==list(job)
        values,marks=parse(job,record[1])
        bins[name].extend(marks)
        d[job]=values,sorted(marks)
    for k in range(1,11):
        rows={name:[v[-8:] for (j,z,*_), (v,marks) in d.items() if j==name and z==k]
              for name in bins}
        p,q=([sum(t) for t in zip(*rows[name])] for name in bins)
        assert p[0]==affine_count(k) and p[1]==q[1]==choices(k)
        print('Mass',k,'labelled',p[1],'first',p[0],'second',q[0])
    assert set(bins['split'])==set(bins['quadratic'])
    c=sorted(set(bins['split']))
    assert Counter((k,h)for k,h,v in c)=={(1,2):1,(1,3):1,(5,3):1,(6,3):7,(7,3):12}
    return d,c


def residual(keys):
    # In every remaining case with h=3 the input itself is invariant.
    lines=[]
    for k,h,v in keys:
        if h==2:
            assert k==1 and v==(0,)
            continue
        cut=(k+1)//2
        for t in [v[:cut],v[cut:]]:
            assert sorted(t)==sorted(10*j%37 for j in t)
        lines.append(' '.join(map(str,[k,*v])))
    out=run('last',data='\n'.join(lines)+'\n')
    counts=Counter()
    vals=set()
    for line in out.splitlines():
        tag,k,*fields=line.split()
        k=int(k)
        if tag=='done':
            n,m,h=map(int,fields)
            counts[k,'records']+=1
            counts[k,'bases']+=n
            counts[k,'trials']+=m
            assert h==2*(k==1)
        else:
            assert tag=='found' and k==1
            word=tuple(map(int,fields))
            assert len(word)==37
            vals.add(word)
    chi=(0,)+tuple(3 if pow(i,18,37)==1 else -3 for i in range(1,37))
    assert vals=={chi,tuple(-v for v in chi)}
    assert sum(counts[k,'records'] for k in (1,5,6,7))==21
    for k,(p,n,m) in {1:(1,1,924),5:(1,784,60656),6:(7,3976,353154),7:(12,9408,846562)}.items():
        assert (counts[k,'records'],counts[k,'bases'],counts[k,'trials'])==(p,n,m)
    print('Remaining 21 inputs checked. Only the two character choices survive.')


def reflection():
    a=run('check_reflection')
    assert a.split()=='done 8904 3190 7532 1410495 4787670 30102 100656 0'.split()
    assert not run('reflection').strip()
    print('Both length-nine reflection calculations agree.')


def main():
    p=argparse.ArgumentParser(description=__doc__)
    opt=p.add_mutually_exclusive_group()
    opt.add_argument('--full',action='store_true')
    opt.add_argument('--audit',action='store_true')
    opt.add_argument('--reflection',action='store_true')
    opt.add_argument('--jobs',nargs='+',type=int)
    p.add_argument('--workers',type=int,default=1)
    a=p.parse_args()
    rows,keys=read(where/'ranges.json')
    if a.audit:
        print('Arithmetic and retained sets only. No search ran.')
        return
    if a.reflection or a.full:
        reflection()
    if a.reflection:
        return
    if not a.jobs:
        residual(keys)
    jobs=list(rows)
    if a.jobs:
        assert len(a.jobs)==len(set(a.jobs)) and all(0<=i<len(jobs) for i in a.jobs)
        jobs=[jobs[i] for i in a.jobs]
    elif not a.full:
        jobs=[j for j in jobs if j[1]<=5]
    def repeat(job):
        exe,*args=job
        values,marks=parse(job,run(exe,*args))
        assert (values,sorted(marks))==rows[job],job
        return job
    with ThreadPoolExecutor(a.workers) as pool:
        for i,job in enumerate(pool.map(repeat,jobs)):
            print(i+1,'of',len(jobs),job,'matched',flush=True)


if __name__=='__main__':
    main()
