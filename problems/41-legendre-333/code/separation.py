"""Verify a short-vector certificate at length 37 using only integers.

The four marked positions on the 37-cycle encode two positive and two
negative terms. Collisions are allowed, including complete cancellation.
The supplied certificate covers every affine class, up to exchange of signs.
No factorization routine, LLL implementation or floating-point test is used.
"""
from functools import cache
from itertools import combinations_with_replacement, product
import json
from math import gcd, isqrt, prod
from pathlib import Path
import sys


def require(ok, message):
    if not ok:
        raise ValueError(message)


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


def norm(t):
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


def verify(filename):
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
        q = norm(t)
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
    print("37-coordinate distance sieve:",*counts,
          "(parity, remaining shapes, orientations, short vectors)")


if __name__=="__main__":
    verify(sys.argv[1] if len(sys.argv)>1 else
           Path(__file__).resolve().parents[1]/'evidence'/'separation.json')
