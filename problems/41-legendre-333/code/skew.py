"""Skew signs and an order-three action on the other word.

Use --skew in replay.py to regenerate the ordered margins, traverse the
111 lists and run both sign searches. Verify() checks the recorded
survivors at all lags and counts all five lift lists independently.
"""
from collections import Counter,defaultdict
from functools import cache
from itertools import product
from pathlib import Path
from hashlib import sha256
import collections
import itertools
import json
import math
import census
from census import check,project,demand
import check_pair
from orthogonal import rank

if not __debug__:
    raise SystemExit('Run without Python optimization.')

E=Path(__file__).resolve().parents[1]/'evidence'
DIGEST='6786cd5113e896081b78a25c7797b6a7e8802ae0aa84d3c176e016ab23256ee9'
REPS=tuple(pow(2,i,37)for i in range(12))
IX={pow(2,i,37):i%12 for i in range(36)}
IX[0]=12
PATTERNS=(
    (0, (1, -1, -7, -5, -1, 1, 5, 7, 1), (-11, 1, 1, 5, -7, 1, -7, 5, 13)),
    (0, (1, -5, -5, -5, 5, -5, 5, 5, 5), (-7, -5, 13, -7, -1, 7, 1, 5, -5)),
    (0, (1, -1, -5, 7, 1, -1, -7, 5, 1), (-7, -1, 13, -7, 7, 7, 1, -7, -5)),
    (1, (1, -1, -7, -5, 5, -5, 5, 7, 1), (-11, -7, 11, 1, 7, -5, 1, -1, 5)),
    (1, (1, -1, -11, 1, 1, -1, -1, 11, 1), (-5, -11, 5, 1, -1, 5, -5, 11, 1)),
)


def read():
    raw=(E/'skew.json').read_bytes()
    assert sha256(raw).hexdigest()==DIGEST
    return json.loads(raw)


def energy(x):return sum(k*k for k in x)
def pac(x):return tuple(sum(v*w for v,w in zip(x,x[i:]+x[:i]))for i in range(1,5))
def gen():
    targets=defaultdict(list)
    vals=tuple(i for i in range(-21,22,2)if i%3)
    for a,b,c,d in itertools.product(vals,repeat=4):
        if a-b+d not in (5,11):continue
        X=(1,a,b,c,d,-d,-c,-b,-a)
        group=0 if a-b+d==5 else 1
        if energy(X)>585:continue
        if X>min(tuple(X[(r*j)%9]for j in range(9))for r in (1,4,7)):continue
        targets[(group,594-energy(X),tuple(-74-j for j in pac(X)))].append(X)
    for h,S in enumerate(((-13,-1,15),(-9,-1,11))):
       partial=[[s for s in itertools.product(vals,repeat=3)if sum(s)==t]for t in S]
       valid={k[1]for k in targets if k[0]==h}
       pool=defaultdict(list)
       for L in partial[2]:pool[energy(L)].append(L)
       for p in partial[0]:
        if p[0]!=min(p):continue
        for q in partial[1]:
          b=energy(p)+energy(q)
          for e in valid:
             for l in pool.get(e-b,[]):
                Y=tuple(v for t in zip(p,q,l)for v in t)
                if Y>min(Y,Y[3:]+Y[:3],Y[6:]+Y[:6]):continue
                for X in targets.get((h,e,pac(Y)),[]):yield h,X,Y


def fold(a,t):return tuple(sum(a[j::t]) for j in range(t))
def corr(a):
    return tuple(sum(x*y for x,y in zip(a,a[i:]+a[:i]))for i in range(len(a)))


def projected(book):
    for k,item in enumerate(book['scan']):
        for line in item.splitlines():
            if not line.startswith('pair '):continue
            _,i,tag,x,y=line.split()
            a,b=(tuple(2*int(c)-3 for c in v)for v in (x,y))
            assert len(a)==len(b)==111 and int(i)==k
            check(a,b)
            assert a[0]==1 and all(a[-i]==-a[i]for i in range(1,111))
            assert all(a[i]==a[i*10%111]and b[i]==b[i*10%111]for i in range(111))
            assert fold(a,3)==((1,5,-5),(1,11,-11))[int(tag)]
            assert fold(b,3)[0]==(15,-9)[int(tag)]
            assert tuple(sorted(fold(b,3)[1:]))==((-13,-1),(-1,11))[int(tag)]
            assert tuple(book['margins'][k])==tuple(fold(v,37)[j]for v in (a,b)for j in REPS+(0,))
            yield k,int(tag),a,b


def profile(a,t,skew):
    return tuple(a[(37*t+75*pow(2,j,37))%111]for j in range(6 if skew else 12))
def sizes(a,t,goal,skew=False):
    v=profile(a,t,skew)
    counts=Counter({(0,0,0):1})
    for c in v:
        inc=[]
        if abs(c)==3:inc.append((c//3,)*3)
        else:
           for j in range(3):
              inc.append(tuple(-c if j==h else c for h in range(3)))
        if skew:inc=[tuple(v[i]-v[-i] for i in range(3)) for v in inc]
        new=Counter()
        for x,n in counts.items():
            for s in inc:new[tuple(i+j for i,j in zip(x,s))]+=n
        counts=new
    center=tuple(1 if h%6==1 else -1 for h in goal)
    if any(h%3==0 for h in goal)or sum(center)!=a[37*t]:return 0
    if skew and center[0]!=1:return 0
    return counts[tuple((h-k)//3 for h,k in zip(goal,center))]
@cache
def nine():
    assert sorted(gen())==sorted(PATTERNS)
    return PATTERNS
def choices(t,a,b):
    for j,(g,x,y) in enumerate(nine()):
       if g!=t:continue
       assert fold(x,3)==fold(a,3)
       cand=set()
       for u in (1,-1):
          for h in range(9):
             w=tuple(y[(u*i+h)%9]for i in range(9))
             if fold(w,3)==fold(b,3):cand.add(w)
       assert len(cand)==3
       y=min(cand)
       assert all(x[i]*y[i]%3 for i in range(9))
       s=[sizes(a,h,x[h::3],h==0) for h in (0,1)]+[sizes(b,h,y[h::3])for h in range(3)]
       assert x[0]==1
       z=math.prod(s)
       best=min((max(k,z//k),k,z//k,msk)for msk in range(1,16) if (k:=math.prod(v for l,v in enumerate(s)if msk>>l&1)))if z else None
       yield j,x,y,s,best


def sample(j,a,b,x,y):
    return (' '.join([str(j),enc(a),enc(b),*map(str,x+y)])+'\n').encode()


def jobs(book):
    for k,t,a,b in projected(book):
        for j,x,y,c,bound in choices(t,a,b):
            yield k,j,a,b,x,y,c,bound


@cache
def volume(first):
    # Count the initial A choices by sum and number of threes.
    z=Counter({(0,0):1})
    for v in first:
        new=Counter()
        for a,b,c in product((-3,-1,1,3),repeat=3):
            if a+b+c==v:
                n=sum(abs(q)==3 for q in (a,b,c))
                for (h,t),k in z.items():
                    if n+t<=9:new[h+b-c,t+n]+=k
        z=new
    return {(h//2-1,n):m for (h,n),m in z.items()if h in (2,4)}


def lifted_margin(m):
    return tuple(m[IX[j]]for j in range(37))


def trit_ranks(y):
    f=lifted_margin(y)
    minus=[];plus=[]
    for j in range(12):
        u=[sum(f[(i+d)%37]for i in range(37)if IX[i]==j)for d in REPS]
        minus.append([(a-b)%3 for a,b in zip(u,u[6:])]+[0]*6)
        plus.append([(a+b)%3 for a,b in zip(u,u[6:])]+[1]+[0]*5)
    return rank(minus),rank(plus)


def metrics(k,m,raw):
    x,y=m[:13],m[13:]
    check(lifted_margin(x),lifted_margin(y))
    assert x[12]==1 and all(x[j]==-x[j+6]for j in range(6))
    assert y[12]==(1 if k<174 else -5)
    *lines,total=raw.splitlines()
    h=total.split()
    assert h[:2]==['row',str(k)]
    r,s,passed,affine,letters,values,hashes,found=map(int,h[2:])
    assert (r,s)==trit_ranks(y)
    assert passed*3**(12-r)>=affine>=0
    tried={};count=0
    for l in lines:
        rec=l.split()
        if rec[0]=='A':
            row,i,n,m,v=map(int,rec[1:])
            assert row==k and m>=v>=0 and (i,n)not in tried
            tried[i,n]=m
            count+=v
        else:assert rec[0]=='pair'
    assert tried==volume(tuple(x[:6]))
    assert passed==count and found==len(lines)-len(tried)
    free=affine*3**(12-s)
    assert free>=letters>=0 and values>=hashes>=found>=0
    return sum(tried.values()),passed,free,letters,values,hashes,found


def signs(job,outputs):
    k,j,a,b,x,y,counts,best=job
    check(x,y)
    first,second=outputs
    assert len(first.splitlines())==1
    *rows,line=second.splitlines()
    assert first.split()[0]==line.split()[0]=='lift'
    p,q=(list(map(int,s.split()[1:]))for s in (first,line))
    assert q[:9]==p[:9]and p[:6]==[j]+counts
    if best:
        assert p[7:9]==sorted(best[1:3])and p[-2]>0
        assert 1<=p[6]<=30 and p[7]==math.prod(v for i,v in enumerate(counts)if p[6]>>i&1)
    else:assert p[6:]==[0]*5
    assert p[-1]==q[-4]==q[-3]==len(rows)
    full=0
    for line in rows:
        tag,n,m,aa,bb=line.split()
        assert tag=='pair' and set(aa+bb)==set('+-')
        u,v=[[1 if c=='+'else -1 for c in w]for w in (aa,bb)]
        assert all(u[i]==u[i*10%333]and v[i]==v[i*10%333]for i in range(333))
        assert fold(u,111)==a and fold(v,111)==b and fold(u,9)==x and fold(v,9)==y
        assert u[0]==1 and all(u[-i]==-u[i]for i in range(1,333))
        d=check_pair.check([u,v])
        bad=d['failed_lags']
        assert not d['accepted'] and d['sums']==[1,1]
        assert len(bad)==int(n) and sum(i%37==0 for i in bad)==int(m)
        assert all(i%3 for i in bad)
        full+=int(m)==0
    assert full==q[-2] and q[-1]==0
    return p[7],p[8],len(rows),full


def verify(data=None):
    book=read() if data is None else data
    ms=book['margins'];scan=book['scan']
    assert len(ms)==len(scan)==281
    assert 44733500**2>2001*10**12 and (44733500-666)**2>2001*10**12
    totals=list(map(sum,zip(*(metrics(k,m,scan[k])for k,m in enumerate(ms)))))
    assert totals==[53133365,137102,24276303612,1026111881,470394657,3,2]
    rows=list(jobs(book))
    assert len(rows)==len(book['lifts'])==6
    counts=list(map(sum,zip(*(signs(t,r)for t,r in zip(rows,book['lifts'])))))
    assert counts[2:]==[30,2]
    print('skew projections',totals,'sign tests',counts)


def enc(w):
    return ''.join(str((v+3)//2)for v in w)
def controls(data):
    cases={}
    for idx,t in ((6,0),(0,1)):
        for row in sorted(data[idx]):
            a,b=row[::1-2*t]
            if not t:b=b[74:]+b[:74]
            if t:a=a[37:]+a[:37]
            check(a,b)
            demand(tuple(project(b,3))==((15,-13,-1),(-9,-1,11))[t])
            demand(tuple(b[j*37]for j in range(3))==(3,-1,-1))
            n=sum(abs(v)==3 for j,v in enumerate(b) if j%37)//3
            x=project(b,37)
            y=tuple(x[pow(2,i,37)]for i in range(12))+(x[0],)
            cases.setdefault((t,n),(a,b,y))
    return cases
def positive(cache):
    rows=controls(census.verify(census.read()))
    s=''.join(' '.join(map(str,(t,n)+y+a))+'\n' for (t,n),(a,b,y) in rows.items())
    f=cache.folder/'skew-positive.in'
    f.write_text(s)
    out=cache.job('skew-positive',[cache.compile('skew'),'control'],stdin=f).read_text()
    reports=[];saved=collections.defaultdict(set)
    for line in out.splitlines():
        a,j,*t=line.split()
        k=int(j)
        if a=='test':
            demand(k==len(reports))
            reports.append(int(t[-1]))
        else:
            demand(a=='pair')
            q=[tuple(2*int(v)-3 for v in w) for w in t[1:]]
            check(*q)
            saved[k].add(tuple(q))
    demand(len(reports)==len(rows))
    for k,(a,b,y) in enumerate(rows.values()):
        demand((a,b) in saved[k] and len(saved[k])==reports[k])
    print('positive',reports)


def select(paths):
    # Apply the skew test before doing any rotations. The catalogue
    # inversion of y is covered on the signs by full reversal of b.
    choices=[]
    count=0
    for name in paths:
        with Path(name).open('rb')as f:
            for s in f:
                count+=1
                a,b=s.split(b'|')
                for x,y in ((a,b),(b,a)):
                    if not x.lstrip().startswith(b'1 '):continue
                    u=list(map(int,x.split()))[1:]
                    if not all(u[j]==-u[6+j]for j in range(6)):continue
                    c,*v=map(int,y.split())
                    choices.append(min(u[j:]+u[:j]+[1]+v[j:]+v[:j]+[c]for j in range(12)))
    assert count==1777795 and len(choices)==364
    return [m for c in (1,-5)for m in sorted(choices,key=lambda w:(w[:12],w[-1],w[13:-1])) if m[-1]==c]


def replay(cache,paths):
    book=read()
    positive(cache)
    assert select(paths)==book['margins']
    base=(E/'cosines.txt').read_bytes().rstrip()+b'\n'
    for k,(m,out) in enumerate(zip(book['margins'],book['scan'])):
        f=cache.folder/f'skew-{k}.in'
        f.write_bytes(base+(' '.join(map(str,m))+'\n').encode())
        cache.job(f'skew-{k}',[cache.compile('skew'),k],stdin=f,out=out.encode())
    for (k,j,a,b,x,y,_,_),expect in zip(jobs(book),book['lifts']):
        f=cache.folder/f'skew-sign-{k}-{j}.in'
        f.write_bytes(sample(j,a,b,x,y))
        for program,out in zip(('skew_lift','check_skew'),expect):
            cache.job(f'{program}-{k}-{j}',[cache.compile(program)],stdin=f,out=out.encode())


if __name__=='__main__':verify()
