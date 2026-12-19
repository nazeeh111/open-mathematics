"""Integer certificates for the character tests at the primitive conductor.

All roots below are of fixed order 333. The input records give coordinates
of algebraic integers. No computation of class groups is required.
"""
from collections import Counter
from functools import cache
from itertools import product
from math import gcd, isqrt, prod

from cubic_arithmetic import U, I, J, factors, stable

if not __debug__:
    raise SystemExit('Run with assertions enabled.')

# The key is (multiplier, character number). The values are the quotient
# order, its two labels, the weight parameter, the characteristic, and
# two character values. The last two values are omitted (zero) in F25.
RULES={
    (10,0): (36,12,31,1,561529,24500,434308),
    (10,16): (36,12,31,1,37,10,13),
    (10,1): (36,24,7,1,111637,55376,29836),
    (10,15): (36,24,7,1,37,26,5),
    (10,2): (18,3,7,1,523,61,162),
    (10,3): (18,3,7,1,73,9,69),
    (10,4): (18,9,5,1,73,72,36),
    (10,11): (18,9,5,1,19,18,15),
    (10,5): (18,3,11,1,73,65,41),
    (10,8): (18,3,11,1,19,8,10),
    (10,17): (18,3,11,1,37,11,3),
    (10,6): (18,3,14,1,73,65,37),
    (10,7): (18,3,14,1,19,8,6),
    (10,9): (18,9,8,1,19,18,9),
    (10,10): (18,9,8,1,19,18,17),
    (10,12): (18,15,2,1,19,12,4),
    (10,13): (18,15,2,1,19,12,9),
    (10,14): (36,0,31,1,37,1,22),
    (112,2): (6,1,5,1,43,7,37),
    (112,4): (12,4,7,1,13,3,11),
    (112,6): (12,4,7,1,13,9,6),
    (112,7): (12,4,7,1,13,9,7),
    (112,5): (12,8,3,1,13,9,8),
    (112,10): (6,1,3,1,7,3,6),
    (112,11): (6,1,4,1,7,3,4),
    (112,13): (6,5,5,1,7,5,5),
    (112,20): (12,8,3,1,5,0,0),
    (112,21): (12,8,3,1,5,0,0),
    (46,2): (6,1,5,1,43,7,37),
    (46,6): (12,4,7,1,13,9,6),
    (46,7): (12,4,7,1,13,9,7),
    (46,11): (6,1,4,1,7,3,4),
    (46,13): (6,5,5,2,7,5,5),
    (46,20): (12,4,5,2,5,0,0),
    (46,21): (12,4,5,2,5,0,0),
}


@cache
def prime(p):
    return p>1 and all(p%k for k in range(2,isqrt(p)+1))


@cache
def period(p):
    assert gcd(p,333)==1
    return next(i for i in range(1,37) if pow(p,i,333)==1)


def product_mod(x,y,q,F):
    # F contains the coefficients in increasing order without the monic term.
    d=len(F)
    z=[0]*(2*d-1)
    for j,a in enumerate(x):
        if a:
            for k,b in enumerate(y):z[j+k]+=a*b
    for j in reversed(range(d-1)):
        t=z.pop()%q
        for k,b in enumerate(F):z[j+k]-=t*b
    return [a%q for a in z]


def power_mod(x,n,q,F):
    z=[1]+[0]*(len(F)-1)
    while n:
        if n%2:z=product_mod(z,x,q,F)
        n//=2
        if n:x=product_mod(x,x,q,F)
    return z


def lift(p,F):
    # The two geometric sums rule out every factor of smaller order.
    f=len(F)
    one=[1]+[0]*(f-1)
    assert prime(p) and f==period(p) and all(0<=c<p for c in F)
    F=F[::-1]
    z=[0,1]+one[2:] if f>1 else [-F[0]]
    q=p**10
    assert power_mod(z,333,p,F)==one
    for _ in range(4):
        r=power_mod(z,333,q,F)
        v=pow(333,-1,q)
        z=product_mod(z,[(a-v*(b-a))%q for a,b in zip(one,r)],q,F)
    out=[one]
    for _ in range(332):out.append(product_mod(out[-1],z,q,F))
    assert product_mod(out[-1],z,q,F)==one
    for d in (9,111):
        assert all(sum(t[j] for t in out[::d])%q==0 for j in range(f))
    return out


@cache
def quotient(d,a,b,t):
    label={h:(a*i+b*j)%d for h,(i,j) in U.items()}
    cosets=[[h for h in U if label[h]==j]for j in range(d)]
    assert all(len(v)==216//d for v in cosets) and label[332]==d//2
    reps=[v[0] for v in cosets]
    w=[sum(h+(h*t)%333<333 for h in c)for c in cosets]
    w=[s-min(w)for s in w]
    n=max(w)
    assert n<=10 and all(w[k]+w[(k+d//2)%d]==n for k in range(d))
    # Orbit sums. First choose coefficients fixed by the kernel on
    # the nine-coordinate, then sum over the image on the 37-coordinate.
    H=cosets[0]
    ker=[h%9 for h in H if h%37==1]
    parts={1:[[j]for j in range(6)],2:[[0],[1,8],[2,7]],3:[[0],[3]],6:[[0]]}[len(ker)]
    lifts={h%37:h for h in H}
    blocks=[]
    for j in range(36//len(lifts)):
        for r0 in parts:
            assert all(sorted(x*h%9 for x in r0)==r0 for h in ker)
            blocks.append(tuple((37*x+9*2**j)*u%333 for u in lifts.values() for x in r0))
    assert len(blocks)==d
    return label,reps,w,blocks


def field_product(u,v,r):
    # In the quadratic extension the second basis element satisfies
    # t^2+t+1=0. It is used only in characteristic five.
    a,b=u
    c,d=v
    return (a*c-b*d)%r,(a*d+b*c-b*d)%r


@cache
def character(target,k):
    d,a,b,t,r,x,y=RULES[target,k]
    label,reps,w,_=quotient(d,a,b,t)
    assert prime(r) and r>3 and label[target] in (d//3,2*d//3)
    if target!=10:assert label[10]==0
    if r==5:
        assert k in (20,21) and d==12
        step=(0,3)
    else:
        assert k<20 and pow(x,6,r)==pow(y,36,r)==1
        i,j=U[reps[1]]
        step=(pow(x,i,r)*pow(y,j,r)%r,0)
    z=[(1,0)]
    for _ in range(d):z.append(field_product(z[-1],step,r))
    assert z.pop()==(1,0) and len(set(z))==d and z[d//2]==(r-1,0)
    if r!=5:
        assert all(z[label[h]]==(pow(x,i,r)*pow(y,j,r)%r,0) for h,(i,j) in U.items())
    assert all(sum(v[l]*c for v,c in zip(z,w))%r==0 for l in (0,1))
    return z


@cache
def auxiliary(r,s):
    b=1
    for _ in range(s+1):
        b=next(t for t in range(b+333*r,b+300*333*r,333*r)if prime(t))
    assert not (b-1)%(666*r)
    u=next(y for a in range(2,b)
           if pow(y:=pow(a,(b-1)//333,b),9,b)!=1 and pow(y,111,b)!=1)
    assert pow(u,333,b)==1
    return b,[pow(u,k,b)for k in range(333)]


def canonical(z):
    # Remainder in the basis eta^i zeta_37^j with i<6 and 1<=j<=36.
    A=[[z[(37*i+9*j)%333] for j in range(37)] for i in range(9)]
    for i in range(6):
        row=A[i]
        for j,b in enumerate(A[6+i%3]):row[j]-=b
    return tuple(c-row[0] for row in A[:6] for c in row[1:])


@cache
def subgroup(p,target):
    # For the two later tests the orbits also include the action of 10.
    H=(1,)if target==10 else (1,10,100)
    return frozenset(pow(p,j,333)*a%333 for j in range(period(p)) for a in H)


def weak(row,target):
    """Unramified support only. For target 112, 37 needs a separate test.
    For a later target the returned cosets include 10. Unless 10 is
    known, only their aggregate equations are valid (pure_37.combine).
    """
    assert target in stable(row.g)
    return [(p,e)for p,e in factors(row.q) if p not in (3,37)
            and not subgroup(p,target).intersection((332,target))]


class Symbols:
    def __init__(self,data):
        self.polys={int(p):v for p,v in data['polys'].items()}
        self.ints={tuple(key):value for key,value in data['integers']}
        assert len(self.ints)==len(data['integers'])

    @cache
    def roots(self,p):
        return lift(p,self.polys[p])

    @cache
    def integer(self,p,key):
        d,a,b,t=key
        label,reps,w,blocks=quotient(*key)
        assert label[p%333]==0
        v=self.ints[p,*key]
        assert len(v)==d and all(isinstance(x,int) for x in v)
        z=[0]*333
        for x,orb in zip(v,blocks):
            for j in orb:z[j]+=x
        h=[(i,x) for i,x in enumerate(z) if x]
        n=max(w)
        # Exact equality J*conjugate(J)=p^n in the ring.
        y=[0]*333
        for i,x in h:
            for j,u in h:y[i-j]+=x*u
        y[0]-=p**n
        assert not any(canonical(y))
        # Check p-adic divisibility at every prime of the cyclic quotient.
        roots=self.roots(p)
        for g,m in zip(reps,w):
            if m:
                v=[(x,roots[i*g%333])for i,x in h]
                assert all(not sum(x*row[j] for x,row in v)%p**m
                           for j in range(len(self.polys[p])))
        return h

    @cache
    def residue(self,p,target,k,s):
        z=character(target,k)
        key=RULES[target,k][:4]
        r=RULES[target,k][4]
        b,basis=auxiliary(r,s)
        assert p!=b
        terms=self.integer(p,key)
        acc=[1,1]
        for g,exponents in zip(quotient(*key)[1],z):
            v=sum(x*basis[i*g%333] for i,x in terms)%b
            assert v
            for l,e in enumerate(exponents):
                acc[l]=acc[l]*pow(v,e,b)%b
        return tuple(pow(x,(b-1)//r,b)for x in acc)

    @cache
    def entry(self,p,h,target,k,s):
        d,a,b,t,r,_,_=RULES[target,k]
        labels=quotient(d,a,b,t)[0]
        if labels[p%333]:return 1
        m=len(subgroup(p,target))
        w=character(target,k)[labels[h]]
        A,B=self.residue(p,target,k,s)
        if k==21:x,y=w[1],w[0]-w[1]
        else:x,y=w[0],-w[1]
        q=auxiliary(r,s)[0]
        return pow(pow(A,x,q)*pow(B,y,q)%q,m,q)

    @cache
    def valuations(self,row,p,e):
        assert row.g in (9,37)
        if p%333 not in stable(row.g):
            assert not e%3
            return [e//3]*3
        if row.g==37:
            M,*vv=row.periods()
            terms=[(0,M)]+[(9*j,vv[t%3])for j,t in J.items()]
        else:
            x,y=row.W
            terms=[(0,row.t),(37,x),(-37,x),(148,y),(-148,y)]
        tab=self.roots(p)
        w=[]
        for h in (1,2,4):
            v=[sum(x*tab[h*i%333][j]for i,x in terms)%p**10
               for j in range(len(self.polys[p]))]
            n=next(a for a in range(10)if any(z%p**(a+1)for z in v))
            w.append(n)
        assert sum(w)==e
        return w

    def blocks(self,row,target):
        # Each block represents three pairs of complex conjugate orbits.
        parts=[]
        for p,e in weak(row,target):
            vals=self.valuations(row,p,e)
            D=subgroup(p,target)
            done=set()
            for h,(i,j)in U.items():
                n=vals[(j if row.g==37 else i)%3]
                if not n or h in done:continue
                parts.append((p,h,n))
                for r in (h,h*target,h*target**2):
                    for k in D:
                        for g in (r*k%333,-r*k%333):
                            u,v=U[g]
                            assert g not in done and n==vals[(v if row.g==37 else u)%3]
                            done.add(g)
            assert len(done)==72*sum(v>0 for v in vals)
        return parts

    def equations(self,row,target,parts,tests):
        out=[]
        for k,s in tests:
            v=character(target,k)
            r=RULES[target,k][4]
            assert v[0]==(1,0)
            q=auxiliary(r,s)[0]
            assert row.q%q
            columns=[]
            for p,h,n in parts:
                columns.append(tuple(self.entry(p,h*x%333,target,k,s)for x in (1,target,target**2)))
                a,b,c=columns[-1]
                assert a*b*c%q==1
            out.append((q,columns))
        return out

@cache
def differences(n):
    v=[]
    for a in range(-n,n+1):
        for b in range(-n,n+1):
            lo=max(-a,-b,0)
            hi=n-max(a,b,0)
            if lo<=hi:v.append((a,b,lo,hi))
    assert sum(hi-lo+1 for a,b,lo,hi in v)==(n+1)**3
    return v


def collision_search(parts,rules):
    """All difference patterns. Each digit describes (a0-a2,a1-a2)."""
    mods=[p for p,columns in rules]
    tables=[]
    for j,(_,_,n) in enumerate(parts):
        entries=[]
        for a,b,lo,hi in differences(n):
            entries.append(tuple(pow(c[j][0],a,p)*pow(c[j][1],b,p)%p for p,c in rules))
        tables.append(entries)
    blocks=[[],[]]
    size=[1,1]
    for j,row in sorted(enumerate(tables),key=lambda v:-len(v[1])):
        k=int(size[1]<size[0])
        blocks[k].append(j)
        size[k]*=len(row)
    if size[1]<size[0]:blocks.reverse()

    def generate(indices,inverse):
        if not indices:
            yield (1,)*len(mods),0
            return
        s,*t=indices
        entries=tables[s]
        if inverse:
            entries=[tuple(pow(a,-1,p)for a,p in zip(v,mods))for v in entries]
        d=len(entries)
        for v,num in generate(t,inverse):
            for j,u in enumerate(entries):
                yield tuple(x*y%p for x,y,p in zip(v,u,mods)),num*d+j

    def encode(vec):
        u=0
        for x,p in zip(vec,mods):u=u*p+x
        return u

    lookup={}
    for v,i in generate(blocks[0],False):
        lookup.setdefault(encode(v),[]).append(i)
    for v,t in generate(blocks[1],True):
        for i in lookup.get(encode(v),()):
            w=[None]*len(parts)
            for code,indices in zip((i,t),blocks):
                for j in indices:
                    code,a=divmod(code,len(tables[j]))
                    w[j]=differences(parts[j][2])[a]
                assert not code
            yield w


def distribution(parts,rules):
    # Zero differences already give all assignments fixed by the target.
    total=prod(n+1 for _,_,n in parts)
    count=0
    other=[]
    for word in collision_search(parts,rules):
        count+=prod(hi-lo+1 for a,b,lo,hi in word)
        if any(a or b for a,b,lo,hi in word):other.append(word)
    assert count>=total and (count==total)==(not other)
    return total,count,other


def explicit(word):
    lists=[[(t+a,t+b,t) for t in range(lo,hi+1)]for a,b,lo,hi in word]
    yield from product(*lists)
