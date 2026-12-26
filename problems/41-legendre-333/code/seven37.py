"""Check the mass-seven certificate at 37 using Python integer arithmetic.

One line per affine class. The first four indices have positive sign.
The last three have negative sign. Use 0,...,9,a,...,z,_ as digits.
'R' tests a norm residue. 'V' and 'G' give a prime index. 'F' lists
the prime indices with multiplicity, followed optionally by a vertical
bar and JSON containing vectors and odd-degree factors. No factoring
program, lattice reduction algorithm or numerical tolerance is needed.
"""
from collections import Counter
from functools import cache
from itertools import product
from math import comb, gcd, prod
from pathlib import Path
import json

from separation import require, split_prime, valuation, value, parity_inverse
from agreements import size, expanded
from seven_columns import divides

E=Path(__file__).resolve().parents[1]/'evidence'
ALPHABET='0123456789abcdefghijklmnopqrstuvwxyz_'
INV=[0]+[pow(i,-1,37) for i in range(1,37)]


def lucas(p,a,fs):
    require(1<a<p and prod(fs)==p-1 and pow(a,p-1,p)==1,'Lucas power')
    for q in set(fs):
        require(gcd(p,pow(a,(p-1)//q,p)-1)==1,'Lucas order')


def small_primes():
    # Sieve first. Subsequent lines are a witness and indices into
    # the primes already verified, starting with index zero for 2.
    sieve=bytearray(b'\1')*100001
    for i in range(2,317):
        if sieve[i]:sieve[i*i::i]=bytes(len(sieve[i*i::i]))
    return [i for i in range(2,len(sieve)) if sieve[i]]


def prime_table(path):
    ps=small_primes()
    with path.open() as f:
        for line in f:
            a,*ids=map(int,line.split())
            require(ids and min(ids)>=0,'prime indices')
            fs=[ps[i] for i in ids]
            p=1+prod(fs)
            require(p>ps[-1],'increasing prime list')
            lucas(p,a,fs)
            ps.append(p)
    return ps


def images(a,b):
    # Count all different representatives with + at 0 and - at 1.
    require(len(a)==4 and len(b)==3 and set(a).isdisjoint(b),'signed supports')
    out=set()
    for i,j in product(set(a),set(b)):
        u=INV[(j-i)%37]
        out.add(bytes(sorted((r-i)*u%37 for r in a)+sorted((r-i)*u%37 for r in b)))
    return min(out),len(out)


@cache
def powers():
    p=207*37*2**146+1
    lucas(p,10,[2]*146+[3,3,23,37])
    require(p>334**18,'modulus')
    g=pow(10,(p-1)//37,p)
    require(g!=1 and pow(g,37,p)==1,'evaluation root')
    return p,[[pow(g,i*j,p) for j in range(37)] for i in range(37)]


def norm(a,b):
    # All 18 conjugates are positive and at most 334. Recover the
    # integer from its residue at one prime larger than 334^18.
    p,rows=powers()
    u,v,w,z=a
    r,s,h=b
    y=[t[u]+t[v]+t[w]+t[z]-t[r]-t[s]-t[h] for t in rows]
    q=1
    for j in range(1,19):
        q=q*(334-y[j]*y[-j])%p
    require(0<q<=334**18 and q%37==0,'positive real norm')
    return q


def target(a,b):
    x=[a.count(i)-b.count(i) for i in range(37)]
    t=[334]+[0]*36
    for u,v,j in ((a,a,-1),(b,b,-1),(a,b,1),(b,a,1)):
        for i,k in product(u,v):t[i-k]+=j
    return x,t


def common(t,p):
    # The cyclotomic polynomial is square-free modulo p != 37.
    f=[1]*37
    g=[a%p for a in t]
    while g and not g[-1]:g.pop()
    while g:
        m=pow(g[-1],-1,p)
        while len(f)>=len(g):
            c=f[-1]*m%p
            for j in range(-len(g),0):f[j]=(f[j]-g[j]*c)%p
            while f and not f[-1]:f.pop()
        f,g=g,f
    return [i*pow(f[-1],-1,p)%p for i in f]


@cache
def degree(p):
    require(p!=37,'unramified prime')
    return next(i for i in range(1,37) if pow(p,i,37)==1)


@cache
def symbol(p,r):
    # Evaluate 1+r+...+r^(i-1) as a quotient of differences.
    h=pow(r-1,-1,p)
    y=1
    for i in range(1,37):
        y=y*pow((pow(r,i,p)-1)*h%p,pow(i,4,37),p)%p
    w=pow(y,(p-1)//37,p)
    return next(i for i in range(37) if pow(r,i,p)==w)


def cubic_pair(p,k,t,f,g):
    d=degree(p)
    require(d==k and d>1 and d%2 and f!=g,'paired degrees')
    # Every irreducible factor of Phi_37 has degree d at p, so
    # divisibility already guarantees irreducibility at this degree.
    for a in (f,g):
        require(len(a)==d+1 and a[-1]==1 and all(type(v) is int and 0<=v<p for v in a),
                'monic factor')
        require(divides([1]*37,a,p) and divides(t,a,p),'factor divides')
    require([v*pow(f[0],-1,p)%p for v in reversed(f)]==g,'reciprocal factors')


def vectors(x,t,e,factors,extra):
    linear=[]
    fixed=[]
    free={}
    for p,k in factors.items():
        d=degree(p)
        require(k%d==0,'order')
        if d==1:
            linear.extend(split_prime(t,p,k))
        elif d%2==0:
            f=common(t,p)
            if extra:require(len(f)-1==k,'multiplicity of fixed primes')
            fixed.append((p,f))
        else:
            free[p]=k
    # All nonsplit primes have symbol zero. The two conjugate
    # evaluations of a split prime have opposite symbols.
    chi=[symbol(p,r%p) for p,m,r,s,k in linear]
    allowed={u for u in product(*(range(k+1) for p,m,r,s,k in linear))
             if sum(c*(2*i-pair[4]) for c,i,pair in zip(chi,u,linear))%37==0}
    if not extra:
        require(not allowed,'missing short vectors')
        return 'character',0,None
    groups,pairs=extra
    for p,f,g in pairs:cubic_pair(p,free.pop(p),t,f,g)
    require(not free,'unassigned odd degree')
    todo={u+v for u in allowed for v in product((0,1),repeat=len(pairs))}
    count=len(todo)
    require(count and len(groups)*2==count,'number of test vectors')
    inv=parity_inverse(x)
    gaps=[]
    require(1<=e<=35,'ramified multiplicity')
    for group in groups:
        for b in expanded(group):
            require(len(b)==37 and all(type(i) is int for i in b) and sum(b)==0,'test vector')
            require(all(sum(comb(i,h)*v for i,v in enumerate(b))%37==0
                        for h in range(1,e+1)),'Taylor condition')
            require(all(divides(b,f,p) for p,f in fixed),'fixed prime')
            choices=[]
            for p,m,r,s,k in linear:
                lo=k-valuation(value(b,s,m),p,k)
                hi=valuation(value(b,r,m),p,k)
                choices.append(range(lo,hi+1))
            for p,f,g in pairs:
                choices.append([i for i,h in enumerate((f,g)) if divides(b,h,p)])
            require(all(choices),'split divisibility')
            todo.difference_update(product(*choices))
            mask=sum((v%2)<<i for i,v in enumerate(b))
            u=[(mask&r).bit_count()%2 for r in inv]
            require(sum(u)%2==0 and all((sum(x[i-j] for j,c in enumerate(u) if c)-v)%2==0
                                         for i,v in enumerate(b)),'binary preimage')
            gap=285*sum(u)-sum(i*i for i in b)
            require(gap>0,'length inequality')
            gaps.append(gap)
    require(not todo,'missing orientation')
    return 'vectors',count,min(gaps)


def check(a,b,line,primes):
    q=norm(a,b)
    e=valuation(q,37,36)
    q//=37**e
    if line=='R':
        require(q%37!=1,'norm residue')
        return 'residue',0,None
    require(q%37==1,'retained norm')
    digits,sep,extra=line.partition('|')
    mode,*ids=digits.split()
    ids=list(map(int,ids))
    require(all(i>=0 for i in ids),'index')
    if mode in ('V','G'):
        require(len(ids)==1 and not sep,'one obstruction')
        p=primes[ids[0]]
        k=valuation(q,p,q.bit_length())
        d=degree(p)
        if mode=='V':
            require(k%d,'valuation')
            return 'valuation',0,None
        require(d%2==0 and k and len(common(target(a,b)[1],p))-1>k,'number of fixed primes')
        return 'fixed',0,None
    f=Counter(primes[i] for i in ids)
    require(mode=='F' and prod(p**k for p,k in f.items())==q,'factorization')
    if sep:
        extra=json.loads(extra)
        require(type(extra) is list and len(extra)==2,'vector record')
    return vectors(*target(a,b),e,f,extra)


def verify(folder=E,partial=False):
    ps=prime_table(folder/'seven-primes.txt')
    seen=set()
    sums=Counter()
    minimum=None
    with (folder/'seven.txt').open() as f:
        for line in f:
            word,data=line.strip().split(' ',1)
            s=tuple(ALPHABET.index(c) for c in word)
            a,b=s[:4],s[4:]
            key,m=images(a,b)
            require(key not in seen,'duplicate affine class')
            seen.add(key)
            label,n,g=check(a,b,data,ps)
            sums['marked']+=m
            sums[label]+=1
            sums['orientations']+=n
            if g is not None:minimum=g if minimum is None else min(g,minimum)
    if not partial:
        require(len(seen)==461452 and sums['marked']==size(7),'affine coverage')
    print('Seven at 37',len(seen),dict(sums),'minimum gap',minimum)
    return sums,minimum


if __name__=='__main__':verify()
