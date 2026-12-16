"""Grid consistency, positive graph certificates and lag tests, from pinned data."""
from collections import Counter,defaultdict
from itertools import product
from math import factorial,gcd
from time import process_time
import json
from series import failure, roots, candidate, gcd as poly_gcd
if not __debug__: raise ValueError('Enable assertions')
start=process_time()

def rows(path):
    for line in open('records/'+path):
        tag,*rr=line.split()
        yield tag,list(map(int,rr))

raw={}
groups={}
full={}
for tag,row in rows('prefixes.txt'):
    d,p,*data=row
    if tag=='word':
        n,*w=data
        assert (p,tuple(w)) not in raw and len(w)==d+1 and w[-1]==roots(p,1)[0]
        assert (d,p) not in groups
        raw[p,tuple(w)]=n
        for u in w,w[::-1]:
            for s in [1,-1]:
                v=tuple(x*pow(u[0],-1,p)*s**i%p for i,x in enumerate(u))
                assert full.setdefault((p,v),n)==n
    else:
        assert tag=='group'
        r,nodes,unique,extend,visits,closed,count=data
        assert r==roots(p,1)[0] and 4**(d-1)//(2 if d%2==0 else 1)>=unique>=extend>=closed>=count
        assert count==sum(1 for q,w in raw if p==q and len(w)==d+1)
        assert (d,p) not in groups
        groups[d,p]=unique,extend,closed,count
grid=set()
for d in range(2,17):
    stop=next(x for cap,x in [(10,41),(12,53),(14,61),(16,73)] if d<=cap)
    assert stop**(stop-1-d)>factorial(stop-1)
    for p in range(5,stop,4):
        if all(p%r!=0 for r in range(2,p)): grid.add((d,p))
assert grid==set(groups)
print('grid size and totals (unique, extendible, closed, distinct)',len(grid),list(map(sum,zip(*groups.values()))),len(full),flush=True)
for path in ['pade.txt','direct.txt']:
    counts={}
    records={}
    for tag,row in rows(path):
        d,p,*data=row
        if tag=='filter':
            n,*w=data
            assert (p,tuple(w)) not in records
            records[p,tuple(w)]=n
        else:
            x,y,z=data
            assert (d,p) not in counts
            counts[d,p]=x,y,z
            assert z==sum(1 for q,w in records if q==p and len(w)==d+1)
            if tag=='pade':
                u,v,_,c=groups[d,p]
                assert (x,y,z)==(u,v,c)
            else:
                assert tag=='direct' and x==2*p**(d-1)
    if path[0]=='p':
        assert {(d,p) for d,p in grid if d<=14} <= set(counts) <= grid
        compare=raw
    else:
        assert set(counts)=={(d,p) for d,p in grid if ((d<=5 and p<=17) or (d<=8 and p==5))}
        compare=full
    assert records=={(p,w):n for (p,w),n in compare.items() if (len(w)-1,p) in counts}
    print(path,'groups and sums',len(counts),list(map(sum,zip(*counts.values()))),flush=True)

# Independently solve all normalized prefix systems through degree 6, including
# both high primes that appear in the leading grid as controls.
for d,p in sorted(grid):
    if d>6:continue
    t=roots(p,1)[0]
    x=y=0
    for v in product((1,-1),repeat=2*(d-1)):
        a=(1,)+v[:d-1]
        b=(1,)+v[d-1:]
        if d%2==0 and a[1]<0: continue
        w=candidate(a,b,t,d,p)
        if w is None: continue
        x+=1
        c=sum(a[d-k]*w[d-k]-t*b[d-k]*w[k] for k in range(1,d+1))
        y+=c%p in (0,2*t,p-2*t)
    assert (x,y)==groups[d,p][:2]
print('all 25 small normalized group counts through degree six match',flush=True)

def graph(p,w,n):
    # Every live edge must advance the distance from zero by one, except
    # for the return, which must end at the claimed length. Count paths.
    t=roots(p,1)[0]
    d=len(w)-1
    choices=defaultdict(list)
    for a,b in product((1,-1),repeat=2):
        c=[(a*x-t*b*y)%p for x,y in zip(w[::-1],w)]
        choices[(-c[0])%p].append(c[1:])
    states=[(0,)*d]
    index={states[0]:0}
    back=[[]]
    dist=[0]
    for i,z in enumerate(states):
        for c in choices[z[0]]:
            h=tuple((x+y)%p for x,y in zip(z[1:]+(0,),c))
            j=index.get(h)
            if j is None:
                index[h]=j=len(states)
                states.append(h)
                dist.append(dist[i]+1)
                back.append([])
            back[j].append(i)
    live={0}
    pending=[0]
    for j in pending:
        for i in back[j]:
            assert dist[i]+1==(dist[j] if j else n)
            if i not in live:
                live.add(i)
                pending.append(i)
    ways={0:1}
    for i in sorted(live-{0}):
        ways[i]=sum(ways[j] for j in back[i])
    assert sum(ways[i] for i in back[0])==4
    return len(states),len(live)

def gram(a,b):
    n=len(a[0])
    return [[j,z] for j in range(1-n,n)
            if (z:=sum(u[i]*v[i+j] for u,v in zip(a,b) for i in range(max(0,-j),min(n,n-j))))]
def signs(x):
    assert set(x)<=set('+-')
    return tuple(1 if a=='+' else -1 for a in x)

data={}
for line in open('records/words.jsonl'):
    p,w,*r=json.loads(line)
    assert (p,tuple(w)) not in data
    data[p,tuple(w)]=r
stats=Counter()
table=defaultdict(Counter)
for (p,w),n in full.items():
    d=len(w)-1
    assert len(poly_gcd(w,w[::-1],p))==1
    h=gcd(*(i for i,x in enumerate(w) if x))
    if h>1:
        assert full[p,w[::h]]*h==n
        table[d]['dilated']+=1
        continue
    length,f,r,l,a,b=data.pop((p,w))
    assert length==n
    assert (r,l)==graph(p,w,n)
    stats['spacing1']+=1
    stats['reachable']+=r
    stats['live']+=l
    stats['firstreturns']+=4
    a,b=[tuple(map(signs,block)) for block in (a,b)]
    assert a!=b and a!=tuple(tuple(-y for y in row) for row in b)
    for x,y in (a,b):
        assert len(x)==len(y)==n
        assert failure(x+(0,)*d,y+(0,)*d,roots(p,1)[0],w,p)==n+d
    u,v=[tuple(tuple((x+s*y)//2 for x,y in zip(A,B)) for A,B in zip(a,b)) for s in [1,-1]]
    assert not gram(u,v) and gram(u,u)==gram(v,v)==f and [0,n] in f
    table[d][n if len(f)==1 else 'var']+=1
    assert p==(13 if n==26 and len(f)==1 else 5)
    if w==(1,4,4,2,2,4,4,4,3,3,2): assert f==[[-7,10],[0,30],[7,10]]
assert not data
print('graph controls',dict(stats))
for d in sorted(table):print(d,dict(table[d]))
print('CPU seconds',process_time()-start)
