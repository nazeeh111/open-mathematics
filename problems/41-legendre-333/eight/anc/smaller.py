"""Recheck the smaller masses needed in the fourteen-margin theorem.
Adapted from the integer checkers accompanying 'Multiplier descent and
the limits of compression for Legendre pairs of length 333'.
"""
from collections import Counter
from functools import cache
from itertools import combinations_with_replacement,product
from math import comb,gcd,isqrt,prod
from pathlib import Path
from arithmetic import (require,parity_inverse,split_prime,valuation,value,symbol)
import json

if not __debug__:raise RuntimeError('Enable assertions.')


def ramification():
    # Check the local unit congruence for the 37-character.
    def mul(a,b):
        return [sum(a[j]*b[i-j]for j in range(37))%1369 for i in range(37)]
    unit=[1]+[0]*36
    v=unit
    for i in range(1,37):
        u=[int(j<i)for j in range(37)]
        for _ in range(pow(i,4,37)):v=mul(v,u)
    x=unit
    for _ in range(36):x=mul(x,v)
    x[0]-=1
    r=[i-x[-1]for i in x]
    assert all(i%37==0 for i in r)and sum(r)%1369==0
    assert gcd(31,36)==1


def primality(certificates):
    # Lucas' order criterion. The order modulo every prime divisor is p-1.
    @cache
    def prove(p):
        require(type(p) is int and p>=2, "positive prime")
        if p<=100000:
            require(all(p%k for k in range(2,isqrt(p)+1)), "small composite")
            return
        a, factors = certificates[str(p)]
        require(type(a) is int and 1<a<p and all(type(q) is int and 2<=q<p for q in factors)
                and prod(factors)==p-1, "Lucas data")
        require(pow(a,p-1,p)==1, "Lucas power")
        for q in set(factors):
            prove(q)
            require(gcd(p,pow(a,(p-1)//q,p)-1)==1, "Lucas order")
    return prove


def shapes():
    # If one signed pair has distinct indices, take it to (0,1).
    # If both pairs collapse their two locations are equal or distinct.
    cases = {(0,1,i,j) for i,j in combinations_with_replacement(range(37),2)}
    cases.update(((0,0,0,0),(0,0,1,1)))
    return cases


def covered(shape):
    a,b,c,d = shape
    if a==b and c==d:
        return {(0,0,int(a!=c),int(a!=c))}
    out = set()
    for r,s,t,u in ((a,b,c,d),(b,a,c,d),(c,d,a,b),(d,c,a,b)):
        if r==s:
            continue
        j = pow(s-r,-1,37)
        out.add((0,1,*sorted(((t-r)*j%37,(u-r)*j%37))))
    # A pair that cancels identically also covers the single-site zero.
    if sorted((a,b))==sorted((c,d)):
        out.add((0,0,0,0))
    return out


def word(shape):
    return [shape[:2].count(j)-shape[2:].count(j) for j in range(37)]


def polynomial(x):
    return [334*int(i==0) - sum(x[j]*x[(j+i)%37] for j in range(37)) for i in range(37)]


def circulant(t):
    # The full circulant has determinant 334 q^2. Fraction-free elimination
    # is exact, with positive pivots because the matrix is positive definite.
    a = [[t[(i-j)%37] for j in range(37)] for i in range(37)]
    prev = 1
    for k in range(36):
        pivot = a[k][k]
        require(pivot>0, "Gram pivot")
        for i in range(k+1,37):
            for j in range(i,37):
                value = pivot*a[i][j]-a[i][k]*a[k][j]
                y,r = divmod(value,prev)
                require(not r, "fraction-free division")
                a[i][j] = a[j][i] = y
        prev = pivot
    q = isqrt(a[-1][-1]//334)
    require(q>0 and q*q*334==a[-1][-1], "real norm")
    return q


def inert_quadratic(t):
    # The only self-conjugate prime still needed after the parity tests.
    # Find x^2-hx+1 in F_73[x] and give the two coefficient functionals.
    p=73
    matches={}
    for h in range(p):
        if any((z*z-h*z+1)%p==0 for z in range(p)):
            continue
        a,b=[1],[0]
        for _ in range(37):
            a.append(-b[-1]%p)
            b.append((a[-2]+b[-1]*h)%p)
        if (a.pop(),b.pop())!=(1,0):
            continue
        tests=(a,b)
        if all(sum(x*y for x,y in zip(row,t))%p==0 for row in tests):
            matches[h]=tests
    require(sorted(matches)==[62,70], "additional valuation obstruction")
    # Either factor is necessary if W exists. Retain the first for
    # verification of the weaker test, as in the original search.
    return matches[62]


def check_vectors(x,t,q,factors,vectors,prove):
    require(len(factors)==len(set(p for p,_ in factors)), "duplicate prime")
    require(all(type(e) is int and e>0 for _,e in factors), "exponents")
    require(prod(p**e for p,e in factors)==q, "norm factorization")
    splits = []
    quad = []
    for p,e in factors:
        prove(p)
        if (p,e)==(73,2):
            quad = inert_quadratic(t)
        else:
            require(p%37==1, "splitting type")
            splits.extend(split_prime(t,p,e))
    possibilities = set(product(*(range(f+1) for *_,f in splits)))
    count = len(possibilities)
    inv = parity_inverse(x)
    smallest=None
    for b in vectors:
        require(len(b)==37 and all(type(i) is int for i in b) and sum(b)==0, "short vector")
        bits = sum((v%2)<<i for i,v in enumerate(b))
        z = [(r&bits).bit_count()%2 for r in inv]
        require(sum(z)%2==0 and all((sum(x[(i-j)%37]*z[j] for j in range(37))-b[i])%2==0
                for i in range(37)), "parity preimage")
        margin=318*sum(z)-sum(i*i for i in b)
        require(margin>0, "length inequality")
        smallest=margin if smallest is None else min(smallest,margin)
        for probe in quad:
            require(sum(i*j for i,j in zip(b,probe))%73==0, "quadratic divisibility")
        ranges = []
        for p,m,r,s,f in splits:
            u = valuation(value(b,r,m),p,f)
            v = valuation(value(b,s,m),p,f)
            require(u+v>=f, "insufficient divisibility")
            ranges.append(range(f-v,u+1))
        possibilities.difference_update(product(*ranges))
    require(not possibilities, "missing prime orientation")
    return count,smallest


def four(filename):
    doc = json.loads(Path(filename).read_text())
    prove = primality(doc['lucas'])
    remaining = shapes()
    counts = [0,0,0,0]
    margins = []
    for shape,data,vectors in doc['cases']:
        require(len(shape)==4 and all(type(x) is int and 0<=x<37 for x in shape), "shape")
        orbit = covered(shape)
        require(orbit and orbit<=remaining, "duplicate or invalid orbit")
        remaining -= orbit
        x = word(shape)
        t = polynomial(x)
        q = circulant(t)
        require(q%37, "ramification")
        if type(data) is int:
            p=data
            prove(p)
            d=next(k for k in range(1,37) if pow(p,k,37)==1)
            require(d%2==0 and valuation(q,p,q.bit_length())%d!=0 and not vectors,
                    "self-conjugate test")
            counts[0]+=1
        else:
            counts[1]+=1
            n,margin=check_vectors(x,t,q,data,vectors,prove)
            counts[2]+=n
            counts[3]+=len(vectors)
            margins.append(margin)
    require(not remaining and counts==[151,50,288,288], "incomplete shape list")
    require(min(margins)==1088, "minimum margin")
    print("Padded shapes",*counts,
          "(parity, remaining shapes, orientations, short vectors)")


def forms(word):
    """All images with a positive entry at zero and a negative entry at one."""
    d=len(word)
    n=(d+1)//2
    a,b=word[:n],word[n:]
    require(d in (3,5,6) and all(type(i) is int and 0<=i<37 for i in word)
            and not set(a).intersection(b),'signed multiset')
    out=set()
    for u,v in ([(a,b)] if d%2 else [(a,b),(b,a)]):
        for i,j in product(set(u),set(v)):
            k=pow(j-i,-1,37)
            w=tuple(sorted(k*(r-i)%37 for r in u)+sorted(k*(r-i)%37 for r in v))
            out.add(w)
    return out


def size(d):
    # Count pairs of disjoint supports of sizes j,k containing 0,1
    # respectively, then positive compositions on the two supports.
    n,m=(d+1)//2,d//2
    return sum(comb(35,j-1)*comb(36-j,k-1)*comb(n-1,j-1)*comb(m-1,k-1)
               for j in range(1,n+1) for k in range(1,m+1))


def norm(t):
    # Matrix of multiplication by t in the basis z^k + z^(-k), k=1..18.
    # Use 1 = -sum_k (z^k + z^(-k)) and fraction-free elimination.
    a=[[t[i-j]+t[(i+j)%37]-2*t[j] for j in range(1,19)] for i in range(1,19)]
    prev=1
    for i in range(17):
        pivot=a[i][i]
        require(pivot!=0,'norm pivot')
        for j in range(i+1,18):
            v=a[j][i]
            for k in range(i+1,18):
                q,r=divmod(a[j][k]*pivot-v*a[i][k],prev)
                require(not r,'exact determinant division')
                a[j][k]=q
        prev=pivot
    require(a[-1][-1]>0,'positive real norm')
    return a[-1][-1]


def quadratic(t,p):
    # For p = -1 mod 37, a nontrivial 37th root cannot be in F_p.
    # Find one factor X^2-hX+1 and return its two coordinate maps.
    for h in range(p):
        if h==2:continue
        a,b=[1],[0]
        for _ in range(37):
            a.append(-b[-1]%p)
            b.append((a[-2]+h*b[-1])%p)
        if (a.pop(),b.pop())==(1,0) and all(sum(x*y for x,y in zip(t,z))%p==0 for z in (a,b)):
            return a,b
    raise ValueError('no quadratic factor')


def expanded(group):
    # Only save one vector when its cyclic reflection also works.
    require(len(group)>0,'empty group')
    if type(group[0]) is int:
        return group,group[:1]+group[:0:-1]
    require(len(group)==2,'pair of vectors')
    return group


def vectors(data,x,t,e,q,d,prove):
    factors,groups=data
    require(len({p for p,k in factors})==len(factors) and
            all(type(k) is int and k>=1 for p,k in factors),'multiplicities')
    require(prod(p**k for p,k in factors)==q,'factorization')
    pairs=[]
    tests=[]
    quadratic_primes=[]
    use_symbol=d==6
    for p,k in factors:
        prove(p)
        if p%37==1:
            pairs.extend(split_prime(t,p,k))
        elif p%37==36 and k==2:
            quadratic_primes.append(p)
        else:
            require(use_symbol and (p,k)==(43,4),'other prime type')
    # At (1-z) ask for one extra power, so the quotient admits a
    # zero-sum representative even if the original evaluation is ramified.
    require(e<36,'range of Taylor test')
    tests.extend((37,[comb(i,j)%37 for i in range(37)]) for j in range(1,e+1))
    todo=set(product(*(range(k+1) for p,m,r,s,k in pairs)))
    if use_symbol:
        # The 37th-power character changes sign at the conjugate root.
        # Each nonsplit factor above is fixed by complex conjugation.
        chars=[symbol(p,r%p) for p,m,r,s,k in pairs]
        todo={a for a in todo if sum((2*j-row[-1])*v
                for j,row,v in zip(a,pairs,chars))%37==0}
        if any(p==43 for p,k in factors):
            require(not todo,'nonquadratic factor with surviving assignment')
    count=len(todo)
    require(count==2*len(groups),'orientation count')
    if not count:return 0,None
    for p in quadratic_primes:
        tests.extend((p,row) for row in quadratic(t,p))
    inv=parity_inverse(x)
    bound=309 if d%2 else 298
    gaps=[]
    for group in groups:
        for b in expanded(group):
            require(len(b)==37 and all(type(c) is int for c in b) and sum(b)==0,'zero-sum b')
            for p,row in tests:
                require(sum(j*k for j,k in zip(row,b))%p==0,'quadratic or ramified prime')
            bits=sum((c%2)<<j for j,c in enumerate(b))
            v=[(r&bits).bit_count()%2 for r in inv]
            require(sum(v)%2==0 and all((sum(x[(i-j)%37] for j,k in enumerate(v) if k)-b[i])%2==0
                                      for i in range(37)),'parity product')
            gap=bound*sum(v)-sum(c*c for c in b)
            require(gap>0,'norm gap')
            gaps.append(gap)
            ranges=[]
            for p,m,r,s,k in pairs:
                lo=k-valuation(value(b,s,m),p,k)
                hi=valuation(value(b,r,m),p,k)
                require(lo<=hi,'split-prime divisibility')
                ranges.append(range(lo,hi+1))
            todo.difference_update(product(*ranges))
    require(not todo,'missing divisor choice')
    return count,min(gaps)


def check(word,obstruction,prove):
    d=len(word)
    cut=(d+1)//2
    x=[word[:cut].count(j)-word[cut:].count(j) for j in range(37)]
    t=[334]+[0]*36
    for i,j in product(range(d),repeat=2):
        t[word[i]-word[j]]+=1 if (i<cut)!=(j<cut) else -1
    q=norm(t)
    e=valuation(q,37,q.bit_length())
    q//=37**e
    require((1<=e<=3) if d%2 else (e==0),'valuation at 37')
    if type(obstruction) is int and obstruction==0:
        require(q%37!=1,'residue of norm')
        return 'residue',0,None
    require(q%37==1,'normalization')
    if type(obstruction) is int:
        p=obstruction
        prove(p)
        require(p!=37,'ramified prime')
        k=next(j for j in range(1,37) if pow(p,j,37)==1)
        require(k%2==0 and valuation(q,p,q.bit_length())%k,'inert valuation')
        return 'valuation',0,None
    n,g=vectors(obstruction,x,t,e,q,d,prove)
    return 'vectors' if n else 'character',n,g


def verify_table(doc,ds):
    prove=primality(doc['lucas'])
    used=set()
    total=Counter()
    counts={d:Counter() for d in ds}
    for word,obstruction in doc['cases']:
        d=len(word)
        require(d in ds,'one-norm')
        orbit=forms(word)
        key=min(orbit)
        require(key not in used,'duplicate orbit')
        used.add(key)
        total[d]+=len(orbit)
        label,n,g=check(word,obstruction,prove)
        c=counts[d]
        c['classes']+=1
        c[label]+=1
        c['assignments']+=n
        if g is not None:c['gap']=min(c.get('gap',g),g)
    require(all(size(d)==total[d] for d in ds),'incomplete affine coverage')
    for d,c in counts.items():
        print('one-norm',d,'normalized pairs',total[d],dict(c))
    return counts


def locate(name):
    p=Path(__file__).resolve().with_name(name)
    if p.is_file():return p
    return p.parents[2]/'evidence'/name


def main():
    ramification()
    four(locate('separation.json'))
    doc=json.loads(locate('distance-six.json').read_bytes())
    counts=verify_table(doc,(6,))[6]
    assert counts==dict(classes=24940,valuation=17871,character=6464,
                        vectors=605,assignments=1280,gap=3526)


if __name__=='__main__':main()
