"""Every H6-invariant pair at 111 with a common action of 10 on the signs.

The verification recomputes the length-nine inputs, ranks, block sizes,
and every terminal rejection. The two complete computations of each
spectral list and its partner test are selected with --six-lifts.
"""
from collections import Counter,defaultdict
from functools import cache
from hashlib import sha256
from itertools import product
from math import prod
from pathlib import Path
import json

from lift import check,project
from lift_check import Block
from six import sequence

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

E=Path(__file__).resolve().parents[1]/'evidence'
templates=json.loads((E/'six.json').read_bytes())
BOOK='6bf26703e40db009948c97a4d89e748e12d5aa76bd82021b3cb4b29f03120946'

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

def smalls():
    req=defaultdict(list)
    for a,k in lift9((-9,-1,11),[(1,1,1),(1,-1,-1),(1,-1,-1)]):req[k].append(a)
    minus=((-1,1,1),(1,-1,1),(1,1,-1))
    for x,y in product(minus,repeat=2):
        for b,k in lift9((-11,1,11),[minus[0],x,tuple(-v for v in y)]):
            target=tuple((594 if i==0 else -74)-h for i,h in enumerate(k))
            for a in req.get(target,()):yield a,b

def normpair(p,side):
    # choose least pair in side order, applying the same decimation to both
    def view(x,k):
        return min(tuple(x[((1+3*k)*i+3*l)%9]for i in range(9))for l in range(3))
    return min((view(p[side],k),view(p[1-side],k))for k in range(3))

def inputs():
    prev=json.loads((E/'sign-lifts.json').read_bytes())['six'][0]['nine']
    L=list(smalls())
    assert len(L)==168==len(set(normpair(p,0)for p in L))
    drop=next(k for k,p in enumerate(L)if normpair(p,0)==normpair(prev,0))
    assert drop==44
    rows=[]
    for i,z in enumerate(templates):
        weights=[sum(abs(h)==1 for v in x[:6]for h in v) for x in z]
        side=int(weights[1]<weights[0])
        assert sorted(weights) in ([12,15],[13,14])
        m=defaultdict(list)
        for j,p in enumerate(L):
            if j==drop:continue
            x,y=normpair(p,side);m[x].append((j,y))
        assert sum(map(len,m.values()))==167
        rows.extend((i,side,x,vs) for x,vs in sorted(m.items()))
    return rows

def specs(j,row):
    i,side,x,params=row
    a,b=(sequence(templates[i][k]) for k in (side,1-side))
    ylist=[y for n,y in params]
    screen=[j,*x,*a]
    partner=[j,*a,*x,*b,len(ylist),*(v for y in ylist for v in y)]
    return tuple((' '.join(map(str,v))+'\n').encode()for v in (screen,partner))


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


def size(z,x,t,d):
    # d=1 is the whole list. At d=2 each opposite pair has equal phase.
    letters=[col[t] for col in z[:6]]*(2//d)
    target=[]
    for v in x[t::3]:
        w=37-v-2*int(center(v)<0)
        if w%(6*d):
            return 0
        target.append(w//(6*d)-sum(a<0 for a in letters))
    return ways(letters.count(1),letters.count(-1)).get(tuple(target),0)


def stats(z,x):
    counts=[size(z,x,t,1)for t in range(3)]
    t=min(range(3),key=lambda t:counts[t])
    n=counts[t]
    f=size(z,x,t,2)
    assert n>0 and f<=n and (n+f)%2==0
    return counts,prod(counts)//n*((n+f)//2)


@cache
def rank(i,side):
    return phase_rank(tuple(sequence(templates[i][1-side])))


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


def bits(v):
    return sum(1<<i for i,c in enumerate(v)if c==-1)


def rowcheck(row,expected):
    assert len(row)==333 and set(row)=={-1,1} and sum(row)==1
    assert all(row[j]==row[10*j%333]for j in range(333))
    assert project(row,111)==expected


def terminal(row,records):
    i,h,x,params=row
    a,b=[sequence(templates[i][k])for k in (h,1-h)]
    return check_terminals(a,b,x,params,records)


def check_terminals(a,b,x,params,records):
    blocks=[Block(x,a,t)for t in range(3)]
    counts=Counter()
    visited=set()
    for line in records:
        t=line.split()
        assert t[0]=='hit' and len(t)==9
        k,u,v,w=map(int,t[2:6])
        assert 0<=k<len(params)
        y=params[k][1]
        ax=sum(z.negative(j)for z,j in zip(blocks,(u,v,w)))
        A=[1-2*(ax>>l&1)for l in range(333)]
        assert set(t[6])=={'+','-'}
        B=[1 if c=='+'else -1 for c in t[6]]
        bx=bits(B)
        assert (k,ax,bx)not in visited
        visited.add((k,ax,bx))
        rowcheck(A,a);rowcheck(B,b)
        yy=project(B,9)
        assert tuple(project(A,9))==tuple(x) and all((r-s)%18==0 for r,s in zip(yy,y))
        def corr(d):
            return 4*sum((z&((z<<d)|(z>>(333-d)))).bit_count()for z in (ax,bx))-662
        p=[corr(d)for d in range(1,333)]
        assert all((v+2)%3==0 for v in p)
        counts[k,0]+=1
        if tuple(yy)==tuple(y):
            counts[k,1]+=1
            r=next(i for i,z in enumerate(p,1)if z!=-2)
            assert [r,p[r-1]]==list(map(int,t[7:]))
            assert p[r-1]==sum(A[j]*A[(j+r)%333]+B[j]*B[(j+r)%333]for j in range(333))
        else:
            assert t[7:]==['0','0']
    for z in blocks:z.ways.cache_clear()
    return counts

def validate(j,row,record):
    digest,ns,visits,nkeep,primary,alternate=record
    assert len(bytes.fromhex(digest))==32 and 0<=nkeep<=visits
    i,h,x,params=row
    z=templates[i][h]
    assert stats(z,x)==(ns,visits)
    m=rank(i,h)
    assert m==(30 if i==8 else 28)
    for side,u in ((h,x),*((1-h,y)for num,y in params)):
        assert [sum(map(center,u[t::3]))for t in range(3)]==templates[i][side][-1]
    grouped=defaultdict(list)
    for t,(_,y)in enumerate(params):
        grouped[tuple(map(center,y))].append(t)
    assert len(grouped)==len(primary)
    assert all(int(v.split()[1])==j and v.split()[0]in ('hit','examined')for v in alternate)
    hits=[v for v in alternate if v.startswith('hit ')]
    counters=terminal(row,hits) if hits else Counter()
    tests=[v for v in alternate if v.startswith('examined ')]
    assert len(tests)==len(params)
    for t,line in enumerate(tests):
        assert list(map(int,line.split()[1:]))==[j,t,m,nkeep,counters[t,0],counters[t,1],0]
    for key,line in zip(sorted(grouped),primary):
        ids=grouped[key]
        total=nkeep*len(ids)
        sums=[sum(counters[t,c]for t in ids)for c in (0,1)]
        assert line.split()[0]=='results'
        assert list(map(int,line.split()[1:]))==[j,m,21,len(ids),visits,nkeep,total,total,0,*sums,0]
    return [1,len(params),visits,nkeep,nkeep*len(params),len(hits),sum(counters[t,1]for t in range(len(params)))]


def read():
    data=(E/'six-lifts.json').read_bytes()
    assert sha256(data).hexdigest()==BOOK
    return json.loads(data)


def verify():
    book=read()
    rows=inputs()
    assert len(rows)==len(book['jobs'])==1358
    assert sha256((json.dumps(rows)+'\n').encode()).hexdigest()==book['inputs']
    assert [rank(i,int(sum(abs(a)==1 for c in v[:6]for a in c)<sum(abs(a)==1 for c in u[:6]for a in c)))
            for i,(u,v)in enumerate(templates)]==[28]*8+[30]
    counts=[[0]*7 for _ in templates]
    for j,(row,z)in enumerate(zip(rows,book['jobs'])):
        for c,w in enumerate(validate(j,row,z)):counts[row[0]][c]+=w
    assert sum(len(v[4]) for v in book['jobs'])==1485
    failures=Counter(tuple(map(int,s.split()[7:])) for v in book['jobs'] for s in v[5]
                     if s.startswith('hit '))
    assert failures=={(0,0):57,(1,-14):3,(1,10):3,(1,22):2,(2,10):3}
    assert counts==book['totals'] and all(w[1]==167 for w in counts)
    print('H6 at 111, action 10 on signs:',list(map(sum,zip(*counts))))


def replay(cache,ids=None):
    book=read()
    rows=inputs()
    cos=(E/'cosines.txt').read_bytes().strip()+b'\n'
    if ids is None:ids=range(len(rows))
    for j in ids:
        digest,ns,visits,nkeep,primary,alternate=book['jobs'][j]
        row=rows[j]
        sx,sb=specs(j,row)
        first=cache.folder/'six-lifts-screen.in'
        first.write_bytes(cos+sx)
        for name in ('six_screen','check_six_screen'):
            out=cache.job(name+'-'+str(j),[cache.compile(name)],stdin=first,err=None)
            raw=out.read_bytes()
            assert sha256(raw).hexdigest()==digest
        second=cache.folder/'six-lifts-partner.in'
        second.write_bytes(sb+raw)
        for name,lines in [('six_partner',primary),('check_six_partner',alternate)]:
            out=cache.job(name+'-'+str(j),[cache.compile(name)],stdin=second,err=None)
            assert out.read_text().splitlines()==lines


if __name__=='__main__':
    verify()
