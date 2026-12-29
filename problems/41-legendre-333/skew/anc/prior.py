"""Recheck the earlier common-action calculation and its exact scope.

The projected part uses only skew for A and the order-three action on
both *projections*. The last part of the common-action calculation is
used only for signs that share that action.
"""
from collections import Counter,defaultdict
from functools import cache
from hashlib import sha256
from itertools import product
from pathlib import Path
import collections
import itertools
import json
import math

if not __debug__:
    raise SystemExit("Run Python without -O.")

here=Path(__file__).resolve().parent
E=here if (here/'skew.json').exists() else here.parents[1]/'evidence'


def check(a,b):
    m=len(a)
    assert sum(a)==sum(b)==1 and len(b)==m
    assert all(u+v==668*(i==0)-666//m for i,(u,v) in enumerate(zip(corr(a),corr(b))))


def rank(rows):
    a=[list(r) for r in rows]
    n=0
    for j in range(len(a[0])):
        i=next((k for k in range(n,len(a)) if a[k][j]%3),None)
        if i is None: continue
        a[n],a[i]=a[i],a[n]
        for k in range(n+1,len(a)):
            c=a[k][j]*a[n][j]
            a[k]=[(u-c*v)%3 for u,v in zip(a[k],a[n])]
        n+=1
    return n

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
        assert sum(u)==sum(v)==1
        bad=[i for i,(r,s) in enumerate(zip(corr(u),corr(v))) if i and r+s!=-2]
        assert bad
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

def margins():
    def turn(w,k):
        return w[1+k:]+w[1:k+1]+w[:1]
    ms=set()
    for x,ys in json.loads((here/'columns.json').read_bytes()):
        for y in ys:
            if len(y)!=13 or max(map(abs,y))>9:
                continue
            v=min(tuple(turn(x,k)+turn(y,(k+r)%12))
                  for k in range(12) for r in (0,6))
            ms.add(v)
    assert len(ms)==363 and Counter(t[-1] for t in ms)=={1:173,-5:107,7:83}
    return [list(m) for c in (1,-5) for m in sorted(ms,key=lambda w:(w[:12],w[-1],w[13:-1]))
            if m[-1]==c]


def audit(expected):
    doc=read()
    def canon(v):
        x,y=v[:12],v[13:-1]
        return min(tuple(x[k:]+x[:k]+[v[12]]+y[j:]+y[:j]+[v[-1]])
                   for k in range(12) for j in (k,(k+6)%12))
    ms=Counter(canon(v) for v in doc['margins'])
    assert Counter(ms.values())=={1:279,2:1}
    assert {tuple(v) for v in margins()}==set(ms)
    print('common inputs',sum(ms.values()),'distinct after reversing b',len(ms))
    p=sorted((enc(b),enc(a)) for k,t,a,b in projected(doc))
    assert len(p)==2 and sorted(expected)==[b for b,a in p]
    verify(doc)
    print("two projected inputs (b,a)",p,flush=True)


def replay(runner,start=0,end=281,signs=True):
    from cosines import table
    doc=read()
    base=('25846028\n'+' '.join(map(str,table()))+'\n').encode()
    assert 0<=start<=end<=281
    for k in range(start,end):
        data=base+(' '.join(map(str,doc['margins'][k]))+'\n').encode()
        result,_=runner('skew',data,k)
        assert result==doc['scan'][k]
        print('verified margin',k,flush=True)
    if not signs:return
    for (k,j,a,b,x,y,_,_),expected in zip(jobs(doc),doc['lifts']):
        for name,result in zip(('skew_lift','check_skew'),expected):
            out,_=runner(name,sample(j,a,b,x,y))
            assert out==result
        print('verified common lifts',k,j,flush=True)


if __name__=='__main__':
    from verify import B
    audit(B)
