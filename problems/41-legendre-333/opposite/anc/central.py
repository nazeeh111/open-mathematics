"""All exceptional central-column cases and the mixed obstruction at 111."""
from collections import Counter
from itertools import product
from math import prod,gcd
import check_axes as A

if not __debug__:raise RuntimeError("Enable assertions.")
def row_options(u,v):
    # Ordered odd triples with counts forced by their first coordinates.
    for j,k in product(range(-15,16),repeat=2):
        a=[1-2*u,u+j,u-j]
        b=[1-2*v,v+k,v-k]
        if all(s%2 for s in a+b)and sum(s*s for s in a+b)==446:yield j,k

def test_fixed():
    ret={}
    # If both even parts have only column zero at length 111,
    # a three-row even part is (1-2u,u,u), and |1-2u|<=3.
    for a,b in product(range(-1,3),repeat=2):
        opts=list(row_options(a,b))
        if not opts:continue
        c=668-(1-3*a)**2-(1-3*b)**2
        assert all(c==3*(x*x+y*y)for x,y in opts)
        assert all(max(abs(x),abs(y))>3 for x,y in opts)
        assert all(not all(any((t-j)%18==0 for j in (-3,-1,1,3)) for t in (a+x,a-x,b+y,b-y)) for x,y in opts)
        ret[a,b]=c
    assert ret=={(-1,-1):636,(0,1):663,(1,0):663}
    primes={636:[2,3,53],663:[3,13,17],666:[2,3,37]}
    for q,ps in primes.items():
        n=q
        for p in ps:
            assert 2<=p<=53 and all(p%d for d in range(2,p))
            while n%p==0:n//=p
            # Construct the substitution 16 on z, identity elsewhere.
            if p==37:continue
            assert any(pow(p,k,37)==16 and (p==2 or pow(p,k,4)==1)
                       and (p==3 or pow(p,k,3)==1)for k in range(1,73))
        assert n==1
    assert pow(16,9,37)==1 and pow(16,3,37)!=1
    assert pow(3,9,37)==36
    print('Central column alone',sorted(ret.items()))

def key(a,b):
    def rev(v):return v[0],v[2],v[1]
    return min((a,b),(b,a),(rev(a),rev(b)),(rev(b),rev(a)))

def mixed_cases():
    triples=[v for v in product(range(-3,4),repeat=3) if sum(v)==0]
    out=set();hist=Counter()
    for x,y in product(triples,repeat=2):
        mass=sum(map(abs,x+y))
        if not mass or mass>4:continue
        hist[mass,'all']+=1
        if (x[1]-x[2]+y[1]-y[2])%3:continue
        assert mass==4
        hist[mass,'derivative']+=1
        u=-x[0];v=-y[0]
        if not list(row_options(u,v)):continue
        hist[mass,'energy']+=1
        out.add(key(x,y))
    assert out=={((-1,-1,2),(0,0,0)),((-1,0,1),(0,-1,1)),((1,-1,0),(1,0,-1))}
    print('On one opposite column pair',sorted(hist.items()))
    return sorted(out)

def word(v):
    a=[1]+[0]*110
    for t,s in enumerate(v):
        j=next(j for j in range(111)if j%37==1 and j%3==t)
        a[j]=a[-j]=s
    return a

def mixed_norm(x,y):
    # Power sums by the trace of a root of unity, then Newton identities.
    t=[668]+[0]*110
    for v in x,y:
        for j,k in enumerate(v):
            if k:
                for i,w in enumerate(v):t[i-j]-=w*k
    trace=[(3*(k%3==0)-1)*(37*(k%37==0)-1) for k in range(111)]
    applied=[1]+[0]*110
    support=[(i,s)for i,s in enumerate(t)if s]
    sums=[0];chars=[1]
    for d in range(1,37):
        applied=[sum(applied[i-j]*s for j,s in support)for i in range(111)]
        sums.append(A.exact(sum(a*b for a,b in zip(trace,applied)),2*3**d))
        chars.append(A.exact(-sum(sums[k]*chars[d-k]for k in range(1,d+1)),d))
    return chars[-1]

def check():
    test_fixed()
    q=[mixed_norm(word(x),word(y))for x,y in mixed_cases()]
    for n,d in zip(q[:2],(288823,249971),strict=True):
        assert d%4==3 and n%d==0 and gcd(n//d,d)==1
    p=37504340544087264001620749
    r=5009617261811
    assert q[2]==(6661*r*p)**2
    # Use the two residue-degree constraints and the character of the
    # ordinary sum of two squares. The primes here have separate proofs.
    assert 6661%111==1 and p%111==38
    assert p%4==1 and r%4==3 and pow(p,2,111)==1 and p%111!=110
    a=A.gaussian(6661);b=A.gaussian(p)
    options=set()
    for j,k,e in product(range(3),(0,2),[(1,0),(-1,0),(0,1),(0,-1)]):
        z=(r,0)
        for v,n in ((a,j),(b,k)):
            z=A.mul(z,A.mul(A.powi(v,n),A.powi((v[0],-v[1]),2-n)))
        u,t=A.mul(e,z)
        assert u*u+t*t==q[2]
        options.add((u%37,t%37))
    assert (1,0) not in options
    print('Mixed norms',q,'possible residues',sorted(options),flush=True)
    return 6661,r,p
if __name__=='__main__':
    print('Primes requiring verification in verify.py',check())
