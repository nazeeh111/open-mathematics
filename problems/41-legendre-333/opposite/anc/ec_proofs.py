"""Verify the certificates for the primes in both norm calculations.

Small primes are checked by trial division. The other certificates are
Lucas tests or PARI Atkin-Morain chains. Every endpoint has its own proof.
Only integer operations are needed, with no assumptions about file provenance.
"""
from math import gcd,prod,isqrt

if not __debug__:raise RuntimeError("Enable assertions.")

def ec_step(row,q):
    """Prove n prime given an already proved prime q.

    At any prime dividing n the point sP is finite, and q(sP) is the
    identity. If n had a prime divisor <= sqrt(n), Hasse's bound at
    that divisor would put the size of the group strictly below q.
    """
    n,t,s,a,point=row
    x,y=point
    assert all(type(r) is int for r in (n,t,s,a,x,y))
    assert n>3 and s>0 and s*q==n+1-t and t*t<4*n
    assert (isqrt(q)-1)**4>n
    b=(y*y-x*x*x-a*x)%n
    assert gcd(6*(4*a**3+27*b*b),n)==1
    # An affine formula is used only if its denominator is a unit.
    # Opposite points add to the identity, represented by None.
    def plus(P,Q):
        if P is None:return Q
        if Q is None:return P
        u,v=P
        w,z=Q
        if w==u:
            if (v+z)%n==0:return None
            assert v==z
            k=(3*u*u+a)*pow(2*v,-1,n)%n
        else:k=(z-v)*pow(w-u,-1,n)%n
        r=(k*k-u-w)%n
        return r,(k*(u-r)-v)%n
    def times(m,P):
        V=None
        for bit in bin(m)[2:]:
            V=plus(V,V)
            if bit=='1':V=plus(V,P)
        return V
    R=times(s,(x%n,y%n))
    assert R is not None and times(q,R) is None
    return n


def proven(rows):
    good={n for n in range(2,100001) if all(n%i for i in range(2,isqrt(n)+1))}
    for n,method,*args in rows:
        assert type(n)is int and n>100000 and n not in good
        if method=='lucas':
            b,fs=args
            assert set(fs)<=good and prod(fs)==n-1
            assert pow(b,n-1,n)==1
            assert all(gcd(n,pow(b,(n-1)//q,n)-1)==1 for q in set(fs))
        else:
            assert method=='ecpp'
            chain,=args
            m,t,s,_,_=chain[-1]
            q=(m+1-t)//s
            assert q in good
            for row in reversed(chain):q=ec_step(row,q)
            assert n==q
        good.add(n)
    return good
