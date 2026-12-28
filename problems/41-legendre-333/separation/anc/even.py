"""Independent verifier for the 87 even half-sums. Python 3.10 or later.

Reconstruct the column list from the row and column conditions, evaluate
the norm by traces, and use binary elimination to check the final witnesses.
No factorization program or lattice reduction is used in verification.
"""
from collections import Counter
from functools import cache
from itertools import product, permutations
from math import comb, prod, gcd
from pathlib import Path
import json

if not __debug__:
    raise RuntimeError("Enable assertions.")

HERE = Path(__file__).resolve().parent


def labels():
    """Enumerate the possible totals using the two original projected words."""
    by_energy = {}
    for i,j in product(range(-21,22,2),repeat=2):
        x = i,j,1-i-j
        by_energy.setdefault(sum(k*k for k in x),[]).append(x)
    totals = set()
    for n,A in by_energy.items():
        for a,b in product(A,by_energy.get(446-n,())):
            s = tuple((u+v)//2 for u,v in zip(a,b))
            if sum(map(abs,s)) <= 9:
                totals.add(s)
    assert len(totals)==24
    return totals


def even_inputs():
    # In an even array all noncentral columns occur twice.
    allowed = labels()
    choices = list(product(range(-3,4),repeat=3))
    center = [x for x in choices if sum(x)==1]
    other = [x for x in choices if sum(x)==0]
    zero = (0,0,0)
    patterns = set()
    for a,b,c in product(center,other,other):
        if b == zero or sum(map(abs,a+b+b+c+c))!=9:
            continue
        if tuple(x+2*y+2*z for x,y,z in zip(a,b,c)) not in allowed:
            continue
        for j in (range(2,19) if c!=zero else [2]):
            # The noncentral pair at 1 can be exchanged with the pair at j.
            # Sorting the three rows removes the common affine maps modulo 3.
            opts = [(j,tuple(sorted(zip(a,b,c))))]
            if c!=zero:
                u = pow(j,-1,37)
                opts.append((min(u,37-u),tuple(sorted(zip(a,c,b)))))
            patterns.add(min(opts))
    assert len(patterns)==87
    return patterns


def identify(entries):
    x = [0]*111
    for i,c in entries:
        assert type(i) is int and 0<=i<111 and x[i]==0
        assert type(c) is int and 1<=abs(c)<=3
        x[i]=c
    assert sum(map(abs,x))==9 and all(x[i]==x[73*i%111] for i in range(111))
    assert [sum(x[j::37]) for j in range(37)] == [1]+[0]*36
    assert tuple(sum(x[j::3]) for j in range(3)) in labels()
    def col(j):
        return tuple(x[(37*t+75*j)%111] for t in range(3))
    nonzero = [j for j in range(1,19) if any(col(j))]
    assert len(nonzero) in [1,2]
    keys = []
    for i in nonzero:
        j = next((j for j in nonzero if i!=j),None)
        v = j*pow(i,-1,37)%37 if j else 2
        third = col(j) if j else (0,0,0)
        keys.append((min(v,37-v),tuple(sorted(zip(col(0),col(i),third)))))
    return x,min(keys)


def norm(x):
    # Use traces and Newton identities in the field of degree 18.
    t = [334*(s==0)-sum(a*x[i-s] for i,a in enumerate(x)) for s in range(111)]
    assert all(t[i]==t[-i]==t[73*i%111] for i in range(111))
    support = [(i,v) for i,v in enumerate(t) if v]
    a = [1]+[0]*110
    sums = [0]
    coef = [1]
    for k in range(1,19):
        a = [sum(u*a[i-j] for j,u in support) for i in range(111)]
        full = sum(v*(3*(i%3==0)-1)*(37*(i%37==0)-1) for i,v in enumerate(a))
        h,r = divmod(full,4*3**k)
        assert not r
        sums.append(h)
        v,r = divmod(-sum(coef[k-j]*sums[j] for j in range(1,k+1)),k)
        assert not r
        coef.append(v)
    n = coef[-1]
    assert 253**18 <= 3**18*n <= 334**18 and n%3!=0 and n%2!=0
    return n,t


def prime_test(records):
    @cache
    def verify(p):
        assert type(p) is int and p>=2
        if p<=100000:
            assert all(p%i for i in range(2,317) if i*i<=p)
            return
        a,fac=records[str(p)]
        assert type(a) is int and 1<a<p and prod(fac)==p-1 and pow(a,p-1,p)==1
        for v in set(fac):
            assert 1<v<p
            verify(v)
            assert gcd(pow(a,(p-1)//v,p)-1,p)==1
    return verify


def valuation(n,p):
    s = 0
    while n%p==0:
        n//=p
        s+=1
    return s


def divides(poly,f,p):
    tmp = list(poly)
    while len(tmp)>=len(f):
        c = tmp.pop()%p
        for j in range(1,len(f)):
            tmp[-j]=(tmp[-j]-c*f[-j-1])%p
    return all(v%p==0 for v in tmp)


def factors(t,p,k,fs):
    # An exact order-111 root has degree ord_111(p). Thus a monic
    # divisor of Phi_111 of that degree is automatically irreducible.
    assert p not in (3,37) and k>0
    d = next(j for j in range(1,73) if pow(p,j,111)==1)
    assert len(set(map(tuple,fs)))==len(fs) and len(fs)*d==4*k
    for f in fs:
        assert len(f)==d+1 and f[-1]==1 and all(type(c) is int and 0<=c<p for c in f)
        # Verify every root is primitive by division by Phi_111.
        phi = [1]
        for m in range(1,73):
            phi.append(int(m==37)-phi[m-1]-(phi[m-2] if m>=2 else 0))
        assert len(phi)==73
        assert divides(phi,f,p) and divides(t,f,p)
    def image(j,h):
        out=[]
        for g in fs:
            z=[0]*111
            for i,v in enumerate(g):
                z[h*i%111]+=v
            if divides(z,fs[j],p):
                out.append(g)
        a, = out
        return fs.index(a)
    pairs=[]
    seen=set()
    for j in range(len(fs)):
        if j in seen:
            continue
        a={j,image(j,73)}
        b={image(j,110),image(j,38)}
        assert (a|b).isdisjoint(seen)
        seen.update(a|b)
        if p%111==38:
            assert a==b
        else:
            assert a.isdisjoint(b)
            pairs.append((p,[[fs[i] for i in t] for t in (a,b)]))
    assert len(seen)==len(fs)
    return pairs


def preimage(x):
    # Row i of the cyclic convolution matrix and its augmented RHS.
    mask=(1<<111)-1
    eq=[sum((x[i-j]%2)<<j for j in range(111)) | 1<<(111+i) for i in range(111)]
    for h in (3,37):
        for j in range(h):
            eq.append(sum(1<<s for s in range(j,111,h)))
    for j in range(111):
        k=next(i for i in range(j,len(eq)) if eq[i]>>j&1)
        eq[k],eq[j]=eq[j],eq[k]
        for i,z in enumerate(eq):
            if i!=j and z>>j&1:
                eq[i]=z^eq[j]
    assert all(r&mask==1<<j for j,r in enumerate(eq[:111]))
    def weight(b):
        rhs=sum((c%2)<<i for i,c in enumerate(b))
        z=[((r>>111)&rhs).bit_count()%2 for r in eq[:111]]
        assert all(sum(z[i::m])%2==0 for m in (3,37) for i in range(m))
        assert all((sum(x[i-j] for j,v in enumerate(z) if v)-c)%2==0 for i,c in enumerate(b))
        return sum(z)
    return weight


def check(x,data,prove):
    n,t=norm(x)
    if len(data)==1:
        p,=data
        prove(p)
        assert p not in (3,37) and p%3==2
        d=next(i for i in range(1,19) if pow(p,i,37) in (1,36))
        k=valuation(n,p)
        assert d%2 and k%(2*d) and k%d==0
        return 'inert',0,None
    if len(data)==2:
        p,fs=data
        prove(p)
        assert p%111==38 and valuation(n,p)==2
        assert factors(t,p,2,fs)==[]
        return 'fixed',0,None
    e,parts,proofs=data
    assert e==valuation(n,37)<=2
    assert len({p for p,k,fs in parts})==len(parts)
    assert all(1<=k<=18 and p>1 for p,k,fs in parts)
    assert prod(p**k for p,k,fs in parts)*37**e==n
    pairs=[]
    for p,k,fs in parts:
        prove(p)
        assert p%111!=38
        pairs.extend(factors(t,p,k,fs))
    todo=set(product([0,1],repeat=len(pairs)))
    alternatives=len(todo)
    weight=preimage(x)
    gap=None
    assert 2*len(proofs)==alternatives
    for row in proofs:
        assert len(row)==111 and all(type(c) is int for c in row)
        for b in (row,row[:1]+row[:0:-1]):
            assert all(sum(b[i::m])==0 for m in (3,37) for i in range(m))
            assert all((b[j]-b[j-37])%3==0 for j in range(111))
            for i in range(3):
                for j in range(1,2*e+1):
                    assert sum(comb(k%37,j)*b[k] for k in range(i,111,3))%37==0
            allowed=[]
            for p,choice in pairs:
                slots=[k for k,w in enumerate(choice) if all(divides(b,f,p) for f in w)]
                assert slots
                allowed.append(slots)
            todo.difference_update(product(*allowed))
            diff=253*weight(b)-sum(v*v for v in b)
            assert diff>0
            gap=diff if gap is None else min(gap,diff)
    assert not todo
    return 'vectors',alternatives,gap


def verify(path=HERE/'even.json'):
    book=json.loads(path.read_bytes())
    prove=prime_test(book['primes'])
    todo=even_inputs()
    counts=Counter()
    gaps=[]
    for sites,cert in book['entries']:
        x,key=identify(sites)
        todo.remove(key)
        state,total,diff=check(x,cert,prove)
        counts[state]+=1
        counts['choices']+=total
        if diff is not None:
            gaps.append(diff)
    assert not todo
    print('Even arrays',dict(counts),'minimum gap',min(gaps))
    return counts,min(gaps)


if __name__=='__main__':
    verify()
