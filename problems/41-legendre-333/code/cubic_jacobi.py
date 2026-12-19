"""A single exceptional prime in a diagonal cubic, with explicit Jacobi sums."""
from collections import Counter
from functools import cache
from itertools import product
from cubic_symbols import RULES, U, period, prime, character, auxiliary, canonical

if not __debug__:
    raise SystemExit('Run with assertions enabled.')


@cache
def jacobi(p):
    assert prime(p)
    f=period(p)
    assert f in (1,2)
    size=p**f
    if f==1:
        g={140527:5,38629:2}[p]
        def mul(a,b):return a*b%p
        def difference(a):return (1-a)%p
    else:
        g={73:77,593:596}[p]
        c=next(x for x in range(2,p) if pow(x,(p-1)//2,p)==p-1)
        def mul(a,b):
            x,y=divmod(a,p)
            z,w=divmod(b,p)
            return ((x*w+y*z)%p)*p+(y*w+c*x*z)%p
        def difference(a):
            x,y=divmod(a,p)
            return (-x%p)*p+(1-y)%p
    indices=[-1]*size
    x=1
    basis=[]
    for j in range(size-1):
        assert 0<x<size and indices[x]<0
        indices[x]=j%333
        if j%((size-1)//333)==0:basis.append(x)
        x=mul(x,g)
    assert x==1 and len(basis)==333
    coeff=[0]*333
    for x in range(2,size):
        coeff[(indices[x]+indices[difference(x)])%333]+=1
    r=[sum(a*coeff[j-h] for j,a in enumerate(coeff))for h in range(333)]
    r[0]-=size
    assert not any(canonical(r))
    # At degrees one and two the zeros and the product with the
    # conjugate suffice to recover all valuations.
    for h in U:
        s=t=0
        for j,a in enumerate(coeff):
            u,v=divmod(basis[h*j%333],p)
            s+=a*u
            t+=a*v
        count=sum(h*pow(p,l,333)%333<=166 for l in range(f))
        assert (s%p==t%p==0)==(count>0)
    return coeff


@cache
def signal(p,k):
    d,a,b,t,r,x,y=RULES[10,k]
    assert t==1
    character(10,k)
    c=jacobi(p)
    q,roots=auxiliary(r,int(k==6))
    assert q!=p
    z=1
    for h,(i,j)in U.items():
        exponent=pow(x,i,r)*pow(y,j,r)%r
        if h==p%333:assert exponent==1
        val=sum(u*roots[v*h%333] for v,u in enumerate(c))%q
        assert val
        z=z*pow(val,exponent,q)%q
    assert pow(z,(q-1)//r,q)!=1


@cache
def check_periods(tags,g,signs,odd):
    # For g=0 this is the pure ninth field with the first label fixed.
    cols=[]
    for k in tags:
        r,x,y=RULES[10,k][-3:]
        assert pow(x,3,r)==(r-1 if odd else 1)
        a=y*pow(x,-g,r)%r
        cols.append((r,tuple(pow(a,i,r)for i in range(18))))
    alpha=(-1,1) if signs else (-1,0,1)
    def table(start,sgn):
        out=Counter()
        for z in product(alpha,repeat=9):
            out[tuple((sgn*sum(x*y for x,y in zip(z,c[start:start+9])))%p
                      for p,c in cols)]+=1
        return out
    m=table(0,1)
    n=table(9,-1)
    # The known nullspace has period six for odd and antiperiod
    # six for even. Verify the six generators and the exact count.
    s=1 if odd else -1
    assert all((c[i]+s*c[i+6]+c[i+12])%p==0 for p,c in cols for i in range(6))
    assert sum(x*m[v] for v,x in n.items())==len(alpha)**6


@cache
def diagonal_prime(p,g):
    assert p in (73,593,38629,140527) and g in (-1,1)
    if p!=73:
        tags=(0,1)
        for k in tags:signal(p,k)
        check_periods(tags,g,p==593,False)
    if p!=593:
        tags=(2,6,8,10,11) if p==73 else (2,6,8,10,11,13)
        for k in tags:signal(p,k)
        check_periods(tags,g,p==73,True)
    return True
