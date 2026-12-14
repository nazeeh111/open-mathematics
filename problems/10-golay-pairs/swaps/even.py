"""A sign test for an even half-length and a single reflected change.

All arithmetic in the elimination is over the binary field. A polynomial
is stored as an integer with bit i the coefficient of z^i. In a matrix
row bit 0 is the affine constant. No solver or input data are needed.
"""
from collections import Counter
from math import gcd
from check import normalize

if not __debug__:
    raise RuntimeError("use Python with assertions enabled")


def sites(a):
    while a:
        t=a&-a
        yield t.bit_length()-1
        a^=t


def J(n,step=1):
    return ((1<<(n*step))-1)//((1<<step)-1)


def mul(a,b):
    s=0
    for i in sites(a):
        s^=b<<i
    return s


def quotient(a,b):
    u=0
    while a:
        t=a.bit_length()-b.bit_length()
        assert t>=0
        u |= 1<<t
        a ^= b<<t
    return u


def carry(a,b):
    # Return the low and next binary digits of the integer product
    # of the two polynomials with zero-one coefficients.
    u=v=0
    for i in sites(a):
        v ^= u&(b<<i)
        u ^= b<<i
    return u,v


# Row offsets within each of six translates of r. The indices are
# measured from the right endpoint, after the common factor is removed.
OFFSETS=(
    ((0,1,3,5,6),(-6,-5,-3,-1,0,2,3,4,5,7),(-6,-4,-3,-2,-1,1,2,5),
     (-6,-3,-2,0,1,3,4,7),(-4,-1,0,2,3,5,7,8),(-4,-3,-1,1,2)),
    ((0,1,3,4,5),(-2,-1,0,2,3,6),(-2,1,2,4,5,7),
     (1,3,4,6),(0,2,3,5,6,7),(0,1,2))
)


EXCEPTION=(15,16,19,20,23,24,27,29,31,33,35,37,39,42,43,46,47,50,51)


def system(r,m):
    """Reversed coefficient calculation of the paper. The first B+1
    variables are the signs at sites B-i. Unoccupied sites are unused.
    Next come the r+2 independent coefficients of the palindrome W.
    """
    assert r>=2 and m>=1 and m%2
    g=2*r+1
    p=2*g*m
    B=p+r
    K,L=3,1^(1<<g)
    H=K^(1<<(r+1))
    F=(K<<g)^(1<<(r+1))
    Z=J(m,2*g)
    D=1^(mul(J(g),Z)<<(r+1))
    q=quotient(D,K)
    assert q.bit_length()==p-r-1
    U,A=carry(q,F)
    V,C=carry(q,H)
    assert not U&V and U^V==((J(p)<<(r+1))^1^(1<<g))
    fixed=(q<<(3*r+4)) ^ (Z<<(5*r+3))
    fixed^=mul(K,J(2*m-1,g))<<(4*r+2)
    fixed^=mul(D,J(g+1)<<(r+2))
    extra=mul(K,mul(H,A)^mul(F,C))
    assert extra&J(r+1)==0
    fixed^=extra>>(r+1)
    assert fixed.bit_length()<=B+2
    eq=[fixed>>t&1 for t in range(B+2)]
    for support,pol in ((U,H),(V,F)):
        for j in sites(support):
            for s in sites(mul(pol,K)):
                t=s+j-r-1
                assert 0<=t<=B+1
                eq[t]^=2<<j
    for j in range(r+2):
        v=1<<j
        if j<=r:
            v|=1<<(2*r+2-j)
        for t in sites(mul(D,v)):
            eq[t]^=2<<(B+1+j)
    return eq


def add_rows(rows):
    v=0
    for a in rows:v^=a
    return v


def certificate(r,m):
    eq=system(r,m)
    subset=[k*r+h for k,L in enumerate(OFFSETS[r%2]) for h in L]
    assert min(subset)>=0 and max(subset)<len(eq)
    assert add_rows(eq[t] for t in subset)==1


def original(p,r):
    # First determine the partition from the signs moved by reflection.
    n=2*p
    S=J(p)^(1<<(p-r-1))^(1<<(p+r))
    indices=list(sites(S))
    def reversal(u):
        return sum(1<<(n-1-i) for i in sites(u))
    assert len(indices)==p and S^reversal(S)==J(n)
    def edges(a,b):
        return [(a&(a>>k))^(b&(b>>k)) for k in range(1,n)]
    def impose(v,k,rhs):
        return ((v^(v<<k))<<1)|rhs
    def solutions(eq):
        rref=normalize(eq)
        if rref==(1,):return
        dep=sum((v&~1)&-(v&~1) for v in rref)
        free=list(sites(S&~(dep>>1)))
        assert len(free)<=6
        for z in range(1<<len(free)):
            val=1|sum(2<<i for j,i in enumerate(free) if z>>j&1)
            for v in rref:
                if (v&val).bit_count()%2:
                    val^=(v&~1)&-(v&~1)
            assert all((v&val).bit_count()%2==0 for v in eq)
            yield val>>1
    masks=[impose(v,k,v.bit_count()%2) for k,v in enumerate(edges(S,0),1)]
    ans=Counter()
    for part in solutions(masks):
        ans['masks']+=1
        es=edges(part,S^part)
        assert all(v.bit_count()%2==0 for v in es)
        eq=[impose(v,k,(v.bit_count()//2)%2) for k,v in enumerate(es,1)]
        for z in solutions(eq):
            X=[0]*n;Y=[0]*n
            for i in indices:
                X[i]=Y[i]=1-2*(z>>i&1)
                X[n-1-i]=X[i]*(1-2*(part>>i&1))
                Y[n-1-i]=-X[n-1-i]
            assert all(X[i]*Y[i]==2*(S>>i&1)-1 for i in range(n))
            sums=[sum(X[i]*X[i+k]+Y[i]*Y[i+k] for i in range(n-k))
                  for k in range(1,n)]
            assert all(v%16==0 for v in sums)
            if p==26 and r==6:assert sums[7]==-16
            ans['mod16']+=1
            if all(v%32==0 for v in sums):ans['mod32']+=1
            if not any(sums):ans['exact']+=1
    return ans


def test():
    for r in (32,33):
        certificate(r,1)
    print('Right end tests, rows selected', [sum(map(len,line)) for line in OFFSETS])
    for r in range(2,32):
        rows=system(r,1)[:5*r+3]
        assert (normalize(rows)==(1,))==(r!=6),(r,1)
    print('Short parameters 2 to 31, survivors at r = 6')
    for m in range(3,20,2):
        rows=system(6,m)
        assert add_rows(rows[i] for i in EXCEPTION)==1
    print('r = 6 and m >= 3 excluded')
    for p,r in ((2,0),(2,1),(26,6)):
        ans=original(p,r)
        print(p,r,dict(ans))
        assert ans==({'masks':2,'mod16':8,'mod32':8,'exact':8} if p==2
                     else {'masks':2,'mod16':32})
    for p in range(2,88,2):
        for r in range(p):
            d=2*r+1
            allowed=p%4==2 and (d in (1,3) or p%d==0)
            ans=original(p,r)
            assert ans['masks']==2*allowed,(p,r,ans)
            assert ans['mod16']==(8 if p==2 else 32 if (p,r)==(26,6) else 0)
    print('All even half-lengths through 86 match the direct equations.')
    for r in range(32,125):
        for m in (1,3,5):
            certificate(r,m)
    print('The two representative calculations agree with the controls.')


if __name__=='__main__':
    test()
