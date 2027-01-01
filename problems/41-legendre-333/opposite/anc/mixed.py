"""Verify the mixed bound on agreements in one word and differences in the other.

Every possible allocation of conjugate prime ideals is checked. The
arithmetic for split primes adapts the eight-disagreement certificate.
"""
from collections import Counter
from functools import lru_cache
from itertools import product
from math import comb,prod,gcd
from pathlib import Path
import lzma,json
import check_axes as C
import ec_proofs
import unequal as U
if not __debug__:raise RuntimeError("Enable assertions.")


def census(cases,limit=4):
    # Recover the one-word even counts by deconvolving the counts
    # for ordered pairs. For an odd row of weight i, choose the
    # occupied coordinates, signs, and positive multiplicities.
    pair=C.labelled(limit)
    even=[1]
    odd=[1]
    for i in range(1,limit+1):
        even.append(C.exact(pair[i]-sum(even[j]*even[i-j]for j in range(1,i)),2))
        odd.append(sum(comb(18,j)*2**j*comb(i-1,j-1) for j in range(1,i+1)))
    want=[sum(even[j]*odd[i-j]for j in range(i+1))for i in range(limit+1)]
    covered=[0]*(limit+1)
    seen=set()
    assert len({pow(2,i,37)for i in range(36)})==36
    for key,row in cases:
        a,b=map(tuple,key)
        C.valid(a);C.valid(b)
        cost=C.mass(a)+len(b)
        assert 0<=cost<=limit
        orbit=set()
        for j in range(36):
            orbit.add((a,b));orbit.add((a,U.negate(b)))
            a,b=C.turn(a),U.turn(b)
        k=min(orbit)
        assert k not in seen
        seen.add(k)
        covered[cost]+=len(orbit)
    assert want==covered
    print('Labeled mixed profiles',covered,'orbits',len(cases))


def require(ok, message):
    if not ok:
        raise ValueError(message)


def divides(a,f,p):
    b=a[:]
    d=len(f)-1
    while len(b)>d:
        h=b.pop()
        for j in range(d):b[j-d]=(b[j-d]-h*f[j])%p
    return not any(k%p for k in b)


def parity_inverse(x):
    # z has even sum. The other equations are the first 36 cyclic
    # coefficients of x*z=b modulo 2. Row reduction gives a left inverse.
    a = [sum((x[(i-j)%37]%2)<<j for j in range(37)) for i in range(36)]
    a.append((1<<37)-1)
    rhs = [1<<j for j in range(36)] + [0]
    for i in range(37):
        pivot = next((j for j in range(i,37) if a[j]>>i&1),None)
        require(pivot is not None, "singular parity map")
        for data in (a,rhs):
            data[i],data[pivot] = data[pivot],data[i]
        for j in range(37):
            if j!=i and a[j]>>i&1:
                a[j] ^= a[i]
                rhs[j] ^= rhs[i]
    require(a==[1<<i for i in range(37)], "parity inverse")
    return rhs


def valuation(n,p,cap):
    k = 0
    while k<cap and n%p==0:
        n //= p
        k += 1
    return k


def value(v,root,m):
    y = 0
    for a in reversed(v):
        y = (y*root+a)%m
    return y


def split_prime(t,p,e):
    # Use primitive 37th roots modulo p^e. Only valuations up to e matter.
    m = p**e
    for j in range(2,p):
        z = pow(j,(p-1)//37*p**(e-1),m)
        if z%p!=1:
            break
    require(pow(z,37,m)==1 and z%p!=1, "lifted root")
    total = 0
    for k in range(1,19):
        r,s = pow(z,k,m),pow(z,37-k,m)
        u,v = value(t,r,m),value(t,s,m)
        require(u==v, "opposite evaluations")
        f = valuation(u,p,e)
        if f:
            yield p,m,r,s,f
            total += f
    require(total==e, "split-prime valuation total")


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


@lru_cache(8192)
def degree(p):
    require(p!=37,'unramified prime')
    return next(i for i in range(1,37) if pow(p,i,37)==1)


def odd_pair(p,k,t,f,g):
    d=degree(p)
    require(d==k and d>1 and d%2 and f!=g,'paired degrees')
    # Every irreducible factor of Phi_37 has degree d at p, so
    # divisibility already guarantees irreducibility at this degree.
    for a in (f,g):
        require(len(a)==d+1 and a[-1]==1 and all(type(v) is int and 0<=v<p for v in a),
                'monic factor')
        require(divides([1]*37,a,p) and divides(t,a,p),'factor divides')
    require([v*pow(f[0],-1,p)%p for v in reversed(f)]==g,'reciprocal factors')


def vectors(x,t,factors,extra):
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
            require(len(f)-1==k,'multiplicity of fixed primes')
            fixed.append((p,f))
        else:
            free[p]=k
    allowed=product(*(range(k+1) for p,m,r,s,k in linear))
    groups,pairs=extra
    for p,f,g in pairs:odd_pair(p,free.pop(p),t,f,g)
    require(not free,'unassigned odd degree')
    todo={u+v for u in allowed for v in product((0,1),repeat=len(pairs))}
    count=len(todo)
    require(count and groups,'number of test vectors')
    inv=parity_inverse(x)
    gaps=[]
    bound=668-sum(map(abs,x))**2
    assert bound>=587
    for b in groups:
        require(len(b)==37 and all(type(i) is int for i in b) and sum(b)==0,'test vector')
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
        gap=bound*sum(u)-sum(i*i for i in b)
        require(gap>0,'strict bound')
        gaps.append(gap)
    require(not todo,'missing orientation')
    return count,min(gaps)


def verify(data,primes,limit=4):
    census(data,limit)
    counts=Counter()
    gaps=[]
    for item,((a,b),(tag,cert)) in enumerate(data,1):
        d=C.mass(a)+len(b)
        x=[u+v for u,v in zip(C.unpack(a),U.odd(b))]
        assert sum(x)==1 and sum(map(abs,x))<=1+2*d
        t=[668*(j==0)-w for j,w in enumerate(U.ac(x))]
        n=C.det(C.matrix(t))
        assert 587**18<=n<=668**18 and n%37==1
        if tag=='divisor':
            u=cert
            assert type(u)is int and u>1 and n%u==0 and gcd(u,n//u)==1 and u%37!=1
        elif tag=='fixed':
            p=cert
            e=valuation(n,p,n.bit_length())
            assert p in primes and e>0 and degree(p)%2==0 and len(common(t,p))-1>e
        else:
            assert tag=='vectors'
            f,v,r=cert
            assert len(f)==len(dict(f)) and all(p in primes and e>0 for p,e in f)
            assert n==prod(p**e for p,e in f)
            ct,gap=vectors(x,t,dict(f),(v,r))
            counts[d,'allocations']+=ct
            counts[d,'multiples']+=len(v)
            gaps.append(gap)
        counts[d,tag]+=1
        if item%800==0:print('Verified',item,flush=True)
    for i in range(limit+1):
        print('Cost',i,sorted((tag,v)for (m,tag),v in counts.items() if m==i))
    print('Least positive gap',min(gaps))
    return counts


if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--limit',default=4,type=int,choices=[3,4])
    level=p.parse_args().limit
    path=Path(__file__).with_name('mixed'+('-4'if level==4 else '')+'.json.xz')
    data=json.loads(lzma.decompress(path.read_bytes()))
    assert data['kind']=='cross' and data.get('limit',3)==level
    print('Prime proofs',len(data['primes']),Counter(p[1]for p in data['primes']),flush=True)
    verify(data['columns'],ec_proofs.proven(data['primes']),limit=level)
    print('Checked',len(data['columns']),'mixed profiles through cost',level)
    print('Agreements in one word plus disagreements in the other total at least',level+1)
