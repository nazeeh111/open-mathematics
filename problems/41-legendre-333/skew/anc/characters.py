"""Local obstructions for moving ideals. No prime factorization package needed."""
from functools import cache
from math import prod
from itertools import product
from periods import H, Z, root, char37, order, valuation


@cache
def splitting(p):
    if p in (3,37):
        return "ramified", 0
    d = order(p,111)
    group = [pow(p,i,111) for i in range(d)]
    if 110 in group:
        return "even", next(i for i in range(1,d+1) if pow(p,i,111) in {h%111 for h in H})
    return ("fixed" if 10 in group else "moving"),d


class Roots:
    """Arithmetic in (Z/p^m)[r]/(r^2-c) with c nonsquare."""
    def __init__(self,p,m):
        self.p = p
        self.mod = p**m
        self.c = next(c for c in range(2,p) if pow(c,(p-1)//2,p) == p-1)
        self.w = self.generate(3,m)
        self.z = self.generate(37,m)

    def mul(self,u,v):
        a,b = u
        x,y = v
        return ((a*x+self.c*b*y)%self.mod, (a*y+b*x)%self.mod)

    def power(self,u,n):
        v = (1,0)
        for digit in bin(n)[2:]:
            v = self.mul(v,v)
            if digit == '1':
                v = self.mul(v,u)
        return v

    def generate(self,k,m):
        p = self.p
        if p%k == 1:
            a = (root(p,k),0)
        else:
            assert p%k == k-1
            for t in range(1,p):
                a = self.power((t,1),(p*p-1)//k)
                if a[1]%p:
                    break
        # This power kills principal units and acts trivially modulo p.
        u = self.power(a,p**(2*(m-1)))
        assert (u[0]%p, u[1]%p) != (1,0) and self.power(u,k) == (1,0)
        return u


@cache
def roots(p,m):
    return Roots(p,m)


def places(t,p,a,d):
    assert p%111 in (1,38,73) and d in (1,2) and not a%d
    m = a//d
    r = roots(p,m)
    total = 0
    for l in range(12//d):
        x = r.mul(r.w,r.power(r.z,Z[l]))
        y = (0,0)
        for c in reversed(t):
            u,v = r.mul(y,x)
            y = (u+c,v)
        e = min(valuation(z,p) if z else m for z in (*y, r.mod))
        if e:
            total += e*d
            yield p,d,l,e
    assert total == a


@cache
def char19(p):
    if p%3 != 1:
        return 0
    r = roots(p,1)
    assert not r.w[1]
    w = r.w[0]
    trace = (2*r.z[0])%p
    assert r.mul(r.z,(r.z[0],-r.z[1])) == (1,0) or p%37 == 1
    if p%37 == 1:
        trace = (r.z[0]+pow(r.z[0],-1,p))%p
    # A base of at least 32 p^2 keeps the nineteen convolution sums separate.
    bits = 2*p.bit_length()+5
    mask = (1<<bits)-1
    wrap = (1<<(19*bits))-1
    def mul(a,b):
        x = a*b%wrap
        return sum((((x>>(bits*j))&mask)%p)<<(bits*j) for j in range(19))
    def power(a,n):
        b = 1
        while n:
            if n&1:
                b = mul(b,a)
            a = mul(a,a)
            n >>= 1
        return b
    # Group the linear factors by their exponents. Pair the two reductions
    # z, z^-1, whose exponents agree. Exponents matter only modulo 19.
    bucket = [1]*19
    for k in range(18):
        for u in (-1,1):
            v = pow(w,u,p)
            for i in range(1,19):
                e = u*pow(i*pow(15,k,19),-1,19)%19
                a = 1 + (-v*trace%p << (bits*i)) + (v*v%p << (bits*(2*i%19)))
                bucket[e] = mul(bucket[e],a)
        trace = (trace*trace-2)%p
    val = 1
    for j in range(1,19):
        val = mul(val,power(bucket[j],j))
    f = order(p,19)
    y = power(val,(p**f-1)//19)
    v = [(y>>(bits*i))&mask for i in range(19)]
    b = sorted(v)[9]
    assert v.count(b)==18
    return v.index((b+1)%p)*pow(f,-1,19)%19


def force(t,n,info,allow_ray):
    if n < 0:
        return "negative"
    if type(info) is int:
        p = info
        tag,f = splitting(p)
        assert tag == "even" and valuation(n,p) % (2*f) == f
        return "valuation"
    assert prod(p**a for p,a in info) == n
    assert all(a>0 for p,a in info) and len(set(p for p,a in info))==len(info)
    moving = []
    for p,a in info:
        tag,d = splitting(p)
        if tag == "moving":
            moving.extend(places(t,p,a,d))
    if not moving:
        return "fixed"
    # Subtract the smallest entry of each triple. A nonzero triple
    # now means a nonconstant choice. Exponents and their simultaneous
    # negatives give equivalent tests, but neither is dropped here.
    choices = [[b for b in product(range(e+1),repeat=3) if min(b)==0]
               for p,d,l,e in moving]
    possible = [v for v in product(*choices) if any(max(t) for t in v)]
    for code,ell,u in (("c",37,2**31),("d",37,2**17),("e",19,15)):
        if code=="d" and (not allow_ray or n%3==0):
            continue
        weights = []
        for p,d,l,e in moving:
            x = char19(p) if ell==19 else char37(p,code=="d")
            w = [x*d*pow(u,l+12*i,ell)%ell for i in range(3)]
            assert sum(w)%ell == 0
            weights += w
        possible = [v for v in possible if
                    sum(a*b for a,b in zip(sum(v,()),weights))%ell==0]
        if not possible:
            return code
    raise AssertionError(("surviving moving ideal",n,info))
