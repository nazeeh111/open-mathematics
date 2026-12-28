"""Lift both 111-entry arrays with common multiplier 10.

The default run reconstructs all inputs, checks every surviving pair of
sign words directly at every lag, and regenerates list 7 by both methods.
Use --full to recompute all lists, or --jobs 3 5 8 to select some.
"""

from argparse import ArgumentParser
from collections import Counter,defaultdict
from concurrent.futures import ThreadPoolExecutor
from functools import cache
from itertools import product
from math import prod
import json
import subprocess
import tempfile
from pathlib import Path

from data import project,where,trig,corr
import runtime as rt

if not __debug__:
    raise RuntimeError("Enable assertions.")


def demand(x):
    if not x:raise ValueError('Invalid block.')


SIGN=(-1,1)
GROUP={1,10,26}


class Block:
    def __init__(self,x,r,t):
        # The sequence of representatives determines only the ranking.
        groups=[{0}]+[{h*pow(2,k,37)%37 for h in GROUP} for k in range(12)]
        demand(set.union(*groups)==set(range(37)))
        self.positions=[]
        self.choices=[]
        self.sizes=[]
        for g in groups:
            pos=[[i for i in range(t+3*k,333,9) if i%37 in g] for k in range(3)]
            demand(all(len(a)==len(g) for a in pos))
            totals={r[i%111] for s in pos for i in s}
            demand(len(totals)==1)
            signs=[v for v in product(SIGN,repeat=3) if sum(v) in totals]
            if len(g)==1:
                signs=[v for v in signs if all((u-w)%6==0 for u,w in zip(x[t::3],v))]
            self.positions.append(pos)
            self.sizes.append(len(g))
            self.choices.append(signs)
        self.target=tuple(x[t::3])

        @cache
        def ways(j,goal):
            if j==len(groups):return int(goal==(0,0,0))
            return sum(ways(j+1,self.remainder(j,goal,s)) for s in self.choices[j])
        self.ways=ways
        self.count=ways(0,self.target)
        self.known={}

    def remainder(self,j,g,s):
        return tuple(a-self.sizes[j]*b for a,b in zip(g,s))

    def negative(self,idx):
        if idx in self.known:return self.known[idx]
        demand(0<=idx<self.count)
        q=idx
        goal=self.target
        bits=0
        for j,L in enumerate(self.choices):
            for s in L:
                target=self.remainder(j,goal,s)
                m=self.ways(j+1,target)
                if q>=m:
                    q-=m
                    continue
                for p,sig in zip(self.positions[j],s):
                    if sig<0:bits+=sum(1<<k for k in p)
                goal=target
                break
            else:raise ValueError("unreachable block index")
        demand(q==0 and goal==(0,0,0))
        self.known[idx]=bits
        return bits


def lift9(s,c):
    blocks=[]
    for r,z in enumerate(s):
        v=[]
        for a in range(-21,22,2):
            for b in range(-21,22,2):
                t=(a,b,z-a-b)
                if abs(t[-1])<=21 and all((x-y)%6==0 for x,y in zip(t,c[r])):v.append(t)
        blocks.append(v)
    for q in product(*blocks):
        x=tuple(q[k%3][k//3]for k in range(9))
        key=tuple(sum(v*x[(s+j)%9]for j,v in enumerate(x))for s in range(5))
        if key[0]<=585:yield x,key


def normpair(p,side):
    # choose least pair in side order, applying the same decimation to both
    def view(x,k):
        return min(tuple(x[((1+3*k)*i+3*l)%9]for i in range(9))for l in range(3))
    return min((view(p[side],k),view(p[1-side],k))for k in range(3))


def center(v):
    assert v%6 in (1,5)
    return 1 if v%6==1 else -1


@cache
def ways(m,n):
    # Coefficients of (X+Y+Z)^m (1/X+1/Y+1/Z)^n.
    if m+n==0:
        return {(0,0,0):1}
    q=ways(m-1,n) if m else ways(0,n-1)
    ans=Counter()
    for a,k in q.items():
        for j in range(3):
            t=list(a)
            t[j]+=1 if m else -1
            ans[tuple(t)]+=k
    return ans


@cache
def phase_rank(b):
    variables={};indices={}
    for h in range(111):
        if h%37 and abs(b[h])==1:
            u=min(h,h*10%111,h*100%111)
            indices[h]=variables.setdefault(u,len(variables))
    n=len(variables)
    # The differences of the correlations at lifts one and zero have
    # coefficients proportional to b_j b_{j+s}(phase_{j+s}-phase_j).
    rows=[]
    for d in range(1,111):
        if d%37==0 or d!=min(k*d%111 for k in (1,10,100,-1,-10,-100)):
            continue
        v=[0]*n
        for j in range(111):
            h=(j+d)%111
            if j in indices:v[indices[j]]-=b[j]*b[h]
            if h in indices:v[indices[h]]+=b[j]*b[h]
        rows.append(v)
    for t in range(3):
        v=[0]*n
        for j,k in variables.items():
            if j%3==t:v[k]=b[j]
        rows.append(v)
    assert len(rows)==21
    a={}
    for w in rows:
        for j in range(n):
            if w[j]%3:
                if j not in a:
                    a[j]=[w[j]*v%3 for v in w]
                    break
                w=[(x-w[j]*y)%3 for x,y in zip(w,a[j])]
    assert len(a)==21
    return n


def central(u,n):
    # The first n mixed triples have their exceptional sign at depth 0.
    choices=[]
    for v in u:
        if abs(v)==3:
            choices.append([(v//3,)*3])
        else:
            assert abs(v)==1
            choices.append([tuple(-v if i==j else v for j in range(3))for i in range(1 if n else 3)])
            n=max(0,n-1)
    assert n==0
    return product(*choices)


def sizes(z,x):
    counts=[]
    for t in range(3):
        v=[z[(t*37+75*pow(2,i,37))%111]for i in range(12)]
        c=[center(y)for y in x[t::3]]
        assert sum(c)==z[37*t]
        target=tuple((37-y-2*int(s<0))//6-sum(h<0 for h in v)
                     for y,s in zip(x[t::3],c))
        counts.append(ways(v.count(1),v.count(-1)).get(target,0))
    return counts


def plans():
    # The archive holds B first since it has the shorter list of lifts.
    path=where/'pairs.json'
    (template,),jobs=json.loads(path.read_bytes())
    i,k,r,n,b,a=template
    assert (i,k,r,n)==(0,0,1,30)
    assert phase_rank(tuple(b))==24 and phase_rank(tuple(a))==30
    assert all(len(t)==111 and sum(t)==1 and set(t)<=set((-3,-1,1,3))
               and all(t[i]==t[10*i%111]for i in range(111))for t in (b,a))
    assert all(corr(a,i)+corr(b,i)==668*(i==0)-6 for i in range(111))
    choices=[]
    for z,g in ((a,2),(b,1)):
        by=defaultdict(list)
        for m in central(z[::37],g):
            for w,q in lift9(project(z,3),m):by[q].append(w)
        choices.append(by)
    group=defaultdict(set)
    num=0
    for kin,L in choices[0].items():
        goal=tuple((594 if j==0 else -74)-h for j,h in enumerate(kin))
        for x,y in product(L,choices[1].get(goal,())):
            v,u=normpair((x,y),1)
            group[v].add(u)
            num+=1
    expected=[]
    for y,xs in sorted(group.items()):
        lengths=sizes(b,y)
        # All nine-entry profiles here admit lifts one word at a time.
        assert min(lengths)>0 and all(min(sizes(a,x))>0 for x in xs)
        expected.append([0,list(y),[list(x)for x in sorted(xs)],lengths])
    assert expected==jobs
    print('Compatible 9-entry pairs',num,'representatives',sum(len(t[2])for t in jobs),
          'lists',len(jobs),flush=True)
    return [template],jobs


def direct(a,b):
    return [sum(a[j]*a[(j+s)%333]+b[j]*b[(j+s)%333]
                for j in range(333))for s in range(333)]


def check_word(z,t):
    assert len(z)==333 and sum(z)==1 and set(z)=={-1,1}
    assert all(z[i]==z[10*i%333]for i in range(333))
    assert project(z,111)==tuple(t)


def test_hits(job,plan,lines,hist,draw):
    templates,jobs=plan
    i,x,ys,ns=jobs[job]
    *_,b,a=templates[i]
    blocks=[Block(x,b,t)for t in range(3)]
    assert [w.count for w in blocks]==ns
    counts=Counter()
    seen=set()
    for line in lines:
        t=line.split()
        assert t[0]=='hit' and int(t[1])==job and len(t)==9
        k,u,v,w=map(int,t[2:6])
        assert 0<=k<len(ys)
        bm=sum(z.negative(j) for z,j in zip(blocks,(u,v,w)))
        B=[1-2*((bm>>j)&1)for j in range(333)]
        assert set(t[6])=={'+','-'}
        A=[1 if c=='+'else -1 for c in t[6]]
        am=sum(1<<i for i,j in enumerate(A)if j<0)
        assert (k,bm,am)not in seen
        seen.add((k,bm,am))
        check_word(A,a)
        check_word(B,b)
        yy=project(A,9)
        assert project(B,9)==tuple(x) and all((r-s)%18==0 for r,s in zip(yy,ys[k]))
        seq=direct(A,B)
        for h,p in enumerate(seq):
            q=sum((z&((z<<h)|(z>>(333-h)))).bit_count()for z in (am,bm))
            assert p==4*q-662
            assert (p==666 if h==0 else (p+2)%12==0)
        counts[k,0]+=1
        h=next((j for j in range(1,333)if seq[j]!=-2),None)
        if h is None:raise RuntimeError('Legendre pair',A,B)
        if yy==tuple(ys[k]):
            counts[k,1]+=1
            assert [h,seq[h]]==list(map(int,t[7:]))
            hist[h]+=1
            if draw:print('Example',job,k,u,v,w,h,seq[h],sum(r!=-2 for r in seq[1:]),
                          ' '.join(map(str,seq[1:13])))
        else:
            assert t[7:]==['0','0']
    for z in blocks:z.ways.cache_clear()
    return counts


def verify_ten(job,plans,row,hist,draw):
    pairs,lists=plans
    idx,x,ys,ns=lists[job]
    i,k,s,n,a,b=pairs[idx]
    stamp,sizes,visits,kept,primary,alternate=row
    assert len(bytes.fromhex(stamp))==32
    assert tuple(sizes)==tuple(ns) and visits==prod(ns) and 0<=kept<=visits
    hits=[r for r in alternate if r.startswith('hit ')]
    assert all(r.split()[0]in ('hit','examined')and int(r.split()[1])==job for r in alternate)
    counts=test_hits(job,plans,hits,hist,draw)if hits else Counter()
    tests=[r for r in alternate if r.startswith('examined ')]
    assert len(tests)==len(ys)
    groups=defaultdict(list)
    for h,(test,y) in enumerate(zip(tests,ys)):
        assert list(map(int,test.split()[1:]))==[job,h,n,kept,counts[h,0],counts[h,1],0]
        groups[tuple(map(center,y))].append(h)
    assert len(primary)==len(groups)
    for r,c in zip(primary,sorted(groups)):
        ids=groups[c]
        num=len(ids)*kept
        expected=[sum(counts[h,u]for h in ids)for u in (0,1)]
        assert r.startswith('results ')
        assert list(map(int,r.split()[1:]))==[job,n,21,len(ids),visits,kept,num,num,0,*expected,0]
    return [1,len(ys),visits,kept,len(ys)*kept,len(hits),sum(counts[h,1]for h in range(len(ys)))]


def line(values):
    return (' '.join(map(str,values))+'\n').encode()


def replay(j,plan):
    templates,jobs=plan
    idx,x,ys,ns=jobs[j]
    *_,b,a=templates[idx]
    sx=trig().encode()+line([j,*x,*b])
    sp=line([j,*b,*x,*a,len(ys),*(v for y in ys for v in y)])
    out=[]
    for prefix,flags in (('',('0','1')),('check_',('1',))):
        screen=prefix+'six_screen'
        partner=prefix+'six_partner'
        tag=rt.digest(rt.version(screen).encode()+rt.version(partner).encode()+
                      str(flags).encode()+sx+sp)
        path=rt.cache/('list-'+tag+'.json')
        if not path.exists():
            def run(name,argv,stdin):
                p=subprocess.run([rt.build(name)[0],*argv],input=stdin,capture_output=True)
                if b'solution\n' in p.stdout:
                    dest=rt.cache/f'candidate-{j}.txt'
                    dest.write_bytes(sp+p.stdout)
                    raise RuntimeError('Inspect candidate',dest,p.stdout[-1200:])
                if p.returncode:raise RuntimeError(name,p.returncode,p.stderr[-900:])
                return p.stdout
            raw=run(screen,flags,sx)
            assert raw.startswith(line(['trial',j])+line(['blocks',0,*ns]))
            kept=raw.count(b'\n')-3
            assert raw.endswith(line(['visit',0,prod(ns),'retained',kept]))
            results=run(partner,(),sp+raw).decode().splitlines()
            w=[rt.digest(raw),ns,prod(ns),kept,results]
            del raw
            with tempfile.NamedTemporaryFile(dir=rt.cache,delete=False)as tmp:
                tmp.write(json.dumps(w).encode())
            Path(tmp.name).replace(path)
        data=json.loads(path.read_bytes())
        if out:
            assert out[:4]==data[:4]
            out.append(data[-1])
        else:out=data
    return out


def main():
    p=ArgumentParser(description=__doc__)
    which=p.add_mutually_exclusive_group()
    which.add_argument('--jobs',nargs='+',type=int)
    which.add_argument('--full',action='store_true')
    which.add_argument('--check',action='store_true',help='Check stored results only')
    p.add_argument('--examples',action='store_true')
    p.add_argument('--workers',type=int,default=1)
    opt=p.parse_args()
    plan=plans()
    archive=json.loads((where/'signs.json').read_bytes())
    assert archive['inputs']==rt.digest((where/'pairs.json').read_bytes())
    rows=archive['jobs']
    assert len(rows)==len(plan[1])==94
    hist=Counter()
    stats=[verify_ten(j,plan,row,hist,opt.examples) for j,row in enumerate(rows)]
    sums=list(map(sum,zip(*stats)))
    assert sums==[94,196,9217630377,9075261,18939142,111,13]
    assert hist=={1:7,2:5,5:1}
    print('Totals',sums,'first failed lags',dict(hist),flush=True)
    if opt.check:return
    ids=range(len(rows))if opt.full else (opt.jobs or [7])
    assert len(ids)==len(set(ids)) and all(0<=j<len(rows)for j in ids)
    with ThreadPoolExecutor(max_workers=opt.workers)as pool:
        for j,v in zip(ids,pool.map(lambda j:replay(j,plan),ids)):
            assert v==rows[j],j
            print('Two sign searches agree on list',j,flush=True)


if __name__=='__main__':main()
