"""Check the number field obstructions for a reflected skew projection.

Three small xz files are the only data. The leading exclamation mark in a
factor record supplies just one parity witness. Indices in both lists
start with the primes below 100000, indexed starting at zero.
"""
from collections import Counter
from functools import cache
from itertools import product, permutations
from hashlib import sha256
from pathlib import Path
from math import gcd,prod
import lzma, json, time, os

if not __debug__: raise RuntimeError("Enable assertions.")
HERE=Path(__file__).resolve().parent

def primes(check=True):
    a=bytearray([1])*100001
    a[:2]=b'\0\0'
    for i in range(2,317):
        if a[i]:
            for j in range(i*i,100001,i):a[j]=0
    ls=[j for j,t in enumerate(a) if t]
    assert len(ls)==9592
    with lzma.open(HERE/'lucas.txt.xz','rt') as b:
        for line in b:
            g,*labels=map(int,line.split())
            assert labels and 0<=min(labels) and max(labels)<len(ls)
            div=[ls[i] for i in labels]
            p=1+prod(div)
            assert p>ls[-1] and 0<g<p
            if check:
                assert pow(g,p-1,p)==1
                for l in set(div):
                    assert gcd(pow(g,(p-1)//l,p)-1,p)==1
            ls.append(p)
    assert len(ls)==409984+9592
    return ls

def read_inputs():
    with lzma.open(HERE/'factors.txt.xz','rt') as f:rows=f.read().splitlines()
    with lzma.open(HERE/'units.txt.xz','rt') as f:
        aux={}
        for line in f:
            i,kind,z=json.loads(line)
            assert i not in aux and 0<=i<len(rows)
            aux[i]=[kind,z]
    assert len(rows)==126360
    return rows,aux

def det(matrix):
    # Exact elimination by integral minors. Keep the original row positions.
    a=matrix
    scale=sign=1
    while len(a)>1:
        k=next(i for i,row in enumerate(a) if row[0])
        first=a.pop(k)
        sign*=(-1)**k
        p=first[0]
        a=[[(p*x-row[0]*y)//scale for x,y in zip(row[1:],first[1:])] for row in a]
        scale=p
    return sign*a[0][0]

def target(c,digits):
    r=[c]+[0]*36
    for h,value in enumerate(digits):
        j=pow(2,h,37)
        r[j]=r[-j]=2*(int(value)-1)
    t=[667*(i==0)-3*sum(s*r[i-j] for j,s in enumerate(r)) for i in range(37)]
    assert all(x%4==0 for x in t)
    return [v//4 for v in t]

def norm(t):
    # Basis 1, z+z^-1,..., z^17+z^-17. Eliminate the last pair by Phi_37.
    m=[]
    for j in range(18):
        if j==0:u=t[:19]
        else:u=[t[i-j]+t[i+j] for i in range(19)]
        m.append([x-u[18] for x in u[:18]])
    return det(m)

def valuation(n,p):
    assert n and p>=2
    i=0
    while n%p==0:i+=1;n//=p
    return i

@cache
def degree(p):
    assert p%37
    return next(i for i in (1,2,3,4,6,9,12,18,36) if pow(p,i,37)==1)

def parity(p,n):
    assert p>1 and p not in (3,37) and n>0
    a=valuation(n,p)
    d=degree(p)
    assert d%2==0 and pow(p,d//2,111)==110
    assert a%(d//2)==0 and (a//(d//2))%2

def evaluate(v,x,m):
    y=0
    for b in reversed(v):y=(y*x+b)%m
    return y

@cache
def roots(p):
    assert p%37==1
    g=next(pow(i,(p-1)//37,p) for i in range(2,p) if pow(i,(p-1)//37,p)!=1)
    assert pow(g,37,p)==1
    return tuple(pow(g,i,p) for i in range(1,37))

@cache
def characters(p):
    r=roots(p)
    a=r[0]
    k=1
    for j,t in enumerate(r,1):
        k=k*pow((1-t)*pow(1-a,-1,p)%p,pow(j,4,37),p)%p
    s=sum(r[j-1]*(1 if pow(j,18,37)==1 else -1) for j in range(1,37))%p
    assert s*s%p==37
    b=(5+s)*pow(6+s,21,p)%p
    c=(5-s)*pow(6-s,21,p)%p
    e=b*pow(c,-1,p)%p
    return tuple((1, *r).index(pow(v,(p-1)//37,p)) for v in (k,e))

def moving(t,p,e):
    # Order the primes of the real field by the first 18 powers of a root.
    z=roots(p)
    v=[]
    for i,u in enumerate(z[:18],1):
        if evaluate(t,u,p):continue
        if e==1:h=1
        else:
            a=pow(u,p**(e-1),p**e)
            h=valuation(gcd(p**e,evaluate(t,a,p**e)),p)
        assert h>0
        v.append((i,h))
    assert sum(h for _,h in v)==e
    return v

def norm_one(b,m):
    assert m>=2 and len(b)==37
    a=[sum(x*b[j-i] for j,x in enumerate(b))-m*m*(i==0) for i in range(37)]
    assert len(set(a))==1 and m%3

def bad_reduction(b):
    assert max(Counter(x%3 for x in b).values())<36

def linear(n,divisors,proof):
    # Read all valuations back from the proposed generator, at every
    # prime over its denominator, without trusting a reported pole list.
    m,b=proof
    assert n%m==0 and len(b)==36
    b=b+[0]
    norm_one(b,m)
    bad_reduction(b)
    k=m
    key=[]
    for p in divisors:
        if k%p:continue
        assert p%37==1
        e=valuation(m,p)
        k//=p**e
        h=2*e+1
        mod=p**h
        vals=[]
        for a in roots(p):
            r=pow(a,p**(h-1),mod)
            v=valuation(gcd(evaluate(b,r,mod),mod),p)-e
            assert -e<=v<=e
            vals.append(v)
        assert all(i==-j for i,j in zip(vals,reversed(vals)))
        key.extend((p,j,x) for j,x in enumerate(vals[:18],1) if x)
    assert k==1 and key
    return orient(key)

def orient(rows):
    r=tuple(sorted(rows))
    return min(r,tuple((p,j,-x)for p,j,x in r))

def rem(a,b,p):
    x=list(a)
    assert b[-1]==1
    while len(x)>=len(b):
        u=x.pop()%p
        for j,v in enumerate(b[:-1]):x[len(x)+1-len(b)+j]-=v*u
    return tuple(i%p for i in x)

def cubic(t,p,data):
    f,b=data
    assert len(f)==4 and f[-1]==1 and degree(p)==3
    assert not any(rem(t,f,p)) and not any(rem([1]*37,f,p))
    assert len(b)==36
    b=b+[0]
    norm_one(b,p)
    # A sole pole at f. Check divisibility at all other degree-three primes.
    assert any(rem(b,f,p))
    y=[sum(v*b[i-j] for j,v in enumerate(f)) for i in range(37)]
    assert len({v%p for v in y})==1
    return b

def combine(bs):
    for choices in product((0,1,-1),repeat=len(bs)):
        if not any(choices):continue
        a=[1]+[0]*36
        for k,b in zip(choices,bs):
            if k:a=[sum(x*b[(i-j)*k] for j,x in enumerate(a))%3 for i in range(37)]
        bad_reduction(a)

def ray(t,n,F,extra):
    if extra and extra[0]=='parity':
        assert extra[1] in F
        parity(extra[1],n)
        return 'parity',0
    eq=[]
    forced=False
    cubes=[]
    for p,e in F.items():
        if p==37:continue
        d=degree(p)
        assert e%(d//gcd(2,d))==0
        if d%2==0:continue
        if d>1:
            assert d==3 and e==3
            cubes.append(p)
            if p%3==2:forced=True
            continue
        r,s=characters(p)
        for j,h in moving(t,p,e):
            if p%3==2 and h%2:forced=True
            eq.append([(p,j,x,x*r*pow(j,31,37),x*s*pow(j,17,37))
                       for x in range(-h,h+1,1 if p%3==1 else 2)])
    nonzero=set()
    for u in product(*eq):
        if sum(t[-2]for t in u)%37 or sum(t[-1]for t in u)%37:continue
        values=[(p,j,x)for p,j,x,_,_ in u if x]
        if values:nonzero.add(orient(values))
    if cubes:
        assert not nonzero and extra and extra[0]=='cubic'
        assert len(extra[1])==len(cubes)
        combine([cubic(t,p,g)for p,g in zip(cubes,extra[1])])
    elif nonzero:
        assert extra and extra[0]=='linear'
        assert {linear(n,F,x) for x in extra[1]}==nonzero
    else:assert extra is None
    return ('forced' if forced else 'fixed'),len(nonzero)

def mul(x,y):
    a,b=x;c,d=y
    return a*c-b*d,a*d+b*c-b*d

def bar(x):
    a,b=x
    return a-b,-b

def power(x,e):
    a=(1,0)
    for _ in range(e):a=mul(a,x)
    return a

def square(x):
    return mul(x,bar(x))[0]

@cache
def split(p):
    assert p%3==1
    # Cornacchia with discriminant -3, independently of ideal generators.
    r=next(pow(i,(p-1)//3,p) for i in range(2,p) if pow(i,(p-1)//3,p)!=1)
    v=(2*r+1)%p
    assert (v*v+3)%p==0
    a,b=p,min(v,p-v)
    while b*b>p:a,b=b,a%b
    from math import isqrt
    c=isqrt((p-b*b)//3)
    ans=b+c,2*c
    assert square(ans)==p
    return ans

def options(d,F):
    targets=set(product((-1,0,1),repeat=2))
    targets={v for v in targets if square(v)==1}
    for p,e in F.items():
        if p%3==2:
            if e%2:return []
            extra=[(p**(e//2),0)]
        else:
            a=split(p)
            l=e if p==37 else degree(p)//gcd(2,degree(p))
            extra=[mul(power(a,j),power(bar(a),e-j)) for j in range(0,e+1,l)]
        targets={mul(a,b) for a in targets for b in extra}
    rows=set()
    for a,b,c in permutations((-13,-1,15) if d==5 else (-9,-1,11)):
        u=(a-c)//2,(b-c)//2
        x,y=power(u,18)
        for i,j in targets:
            if (x-i)%37 or (y-j)%37 or (u[0]+i)%3 or (u[1]+j)%3:continue
            assert i%2 or j%2
            rows.add((*u,i%2+2*(j%2)))
    return sorted(rows)

def case(i,line,extra,ps):
    c,v,*parts=line.split()
    assert len(v)==18 and set(v)<=set('012')
    c=int(c)
    assert abs(c) in (1,3)
    t=target(c,v)
    n=norm(t)
    assert n%3==1
    if parts==['-']:
        assert n<0 and not extra
        return 'negative',0,None
    assert n>0
    if parts[0][0]=='!':
        j=int(parts[0][1:])
        assert 0<=j<len(ps) and len(parts)==1 and not extra
        parity(ps[j],n)
        return 'parity',0,None
    f=list(map(int,parts))
    assert all(0<=j<len(ps) for j in f)
    F=Counter(ps[j] for j in f)
    assert prod(ps[j] for j in f)==n
    step,count=ray(t,n,F,extra)
    if step!='fixed':return step,count,None
    k,r=divmod(t[0]-4,6)
    assert not r and k>=0
    if k>18:return 'size',count,None
    d=c+4*(v.count('2')-v.count('0'))
    assert d in (5,11)
    allowed=options(d,F)
    if not allowed:return 'norm',count,None
    row=[i,k,*t[:19],len(allowed),*(x for u in allowed for x in u)]
    return 'trial',count,' '.join(map(str,row))

def run(cache_dir=None,segments=None,workers=1):
    from concurrent.futures import ProcessPoolExecutor
    if cache_dir:cache_dir.mkdir(parents=True,exist_ok=True)
    rows,more=read_inputs()
    token=sha256(Path(__file__).read_bytes()+
                 b''.join((HERE/k).read_bytes() for k in ('lucas.txt.xz','factors.txt.xz','units.txt.xz'))).hexdigest()
    def member(prefix):return cache_dir/(prefix+'.'+token+'.json')
    def dump(f,data):
        if not cache_dir:return
        h=sha256(data).hexdigest().encode()
        tmp=f.with_suffix('.new')
        tmp.write_bytes(h+b'\n'+data);tmp.replace(f)
    def use(f):
        h,v=f.read_bytes().split(b'\n',1)
        assert sha256(v).hexdigest().encode()==h
        return v
    prime_cache=member('prime') if cache_dir else None
    if prime_cache and prime_cache.exists():
        lex=json.loads(use(prime_cache))
    else:
        lex=primes()
        if prime_cache:dump(prime_cache,json.dumps(lex).encode())
    print('Prime list',len(lex),flush=True)
    stats=Counter()
    pending=[]
    blocksize=512
    data=[(i,v,more.get(i)) for i,v in enumerate(rows)]
    indices=list(range(0,len(rows),blocksize))
    if segments is not None:
        assert set(segments)<=set(range(len(indices)))
        indices=[indices[i] for i in sorted(set(segments))]
    snapshots={}
    for i in indices:
        f=member(str(i)) if cache_dir else None
        if f and f.is_file():snapshots[i]=json.loads(use(f))
        else:pending.append(i)
    print('Checking',len(pending),'of',len(indices),'blocks',flush=True)
    if pending:
        with ProcessPoolExecutor(max_workers=workers,initializer=init,initargs=(lex,)) as pool:
            tasks={i:pool.submit(scan,data[i:i+blocksize])for i in pending}
            for i,task in tasks.items():
                snapshots[i]=task.result()
                if cache_dir:dump(member(str(i)),json.dumps(snapshots[i]).encode())
                if len(snapshots)%12==0 or len(snapshots)<3:print('Checked',len(snapshots),time.ctime(),flush=True)
    out=[]
    for i in indices:
        for step,h,v in snapshots[i]:
            stats[step]+=1
            stats['generators']+=h
            if v:out.append(v)
    print('Arithmetic',stats,flush=True)
    if segments is None:
        assert sum(stats.values())-stats['generators']==126360
        assert stats['trial']==12227 and stats['generators']==165
    return out

def init(prime_list):
    global checked
    checked=prime_list

def scan(rows):
    return [case(i,line,extra,checked)for i,line,extra in rows]

if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--cache',type=Path)
    p.add_argument('--blocks',nargs='+',type=int)
    p.add_argument('--workers',type=int,default=1)
    p.add_argument('--output',type=Path)
    args=p.parse_args()
    report=run(args.cache,args.blocks,args.workers)
    if args.output:
        args.output.write_text('\n'.join(report)+'\n')
