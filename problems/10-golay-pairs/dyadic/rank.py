"""Independent supplemental rational rank and direct prime-period tests.
Uses the independent checks in columns.py. Run python3 -B rank.py in this directory.
"""
from columns import (mask,sites,gcd,mirrors,find_T,enumerate_signs,span_kernel,rev)
from collections import Counter
from itertools import product
from time import monotonic

def rank(A,L):
    """Euclidean elimination over F2[y], y=x^L. Column images represented
    by ordinary binary polynomials in x. When two leading exponents have
    the same residue mod L, cancel the higher by a y-power of the lower.
    Retained leading residues are distinct: no polynomial combination can
    cancel its top exponent. Clearing denominators gives rational independence.
    """
    J=mask(L)
    piv={}
    for i in range(L):
        c=(A^(J if A>>i&1 else 0))<<i
        while c:
            j=(c.bit_length()-1)%L
            if j not in piv:
                piv[j]=c
                break
            if c.bit_length()<piv[j].bit_length():
                c,piv[j]=piv[j],c
            shift=c.bit_length()-piv[j].bit_length()
            assert shift%L==0
            c ^= piv[j]<<shift
    return len(piv)

def finite_dim(A,L,b):
    cols=[(A^(mask(L) if A>>(i%L)&1 else 0))<<i for i in range(b*L)]
    return len(span_kernel(cols)[1])

def generation(p):
    orbit=set()
    z=1
    while z not in orbit:
        orbit.add(z)
        z=(2*z)%p
    return len(orbit|{p-v for v in orbit})==p-1

def regular(A,p):
    return A in (mask(p), mask(2*p)//3)

def test_masks(k,all_mirror=True):
    L=2*k
    J=mask(L)
    stat=Counter()
    deficient_example=None
    forbidden_example=None
    if all_mirror:
        candidates=(A for A in mirrors(L) if A&1)
    else:
        # All normalized mirror masks with complementary halves.
        def from_palindromes():
            for w in range(1,1<<((k+1)//2),2):
                a=w | (rev(w&mask(k//2),k//2)<<((k+1)//2))
                yield a | ((mask(k)^a)<<k)
        candidates=from_palindromes()
    for A in candidates:
        assert (A^rev(A,L))==J
        r=rank(A,L)
        assert r<=L-1
        unit=gcd(A,J)==1
        if unit:
            assert r==L-1
            stat['unit']+=1
        elif regular(A,k):
            assert r<L-1
            stat['regular']+=1
        elif r==L-1:
            stat['nonunit full']+=1
            forbidden_example=forbidden_example or A
        else:
            stat['nonunit deficient']+=1
            deficient_example=deficient_example or A
        if k<=6:
            assert (finite_dim(A,L,L)==L)==(r==L-1)
    if k in (3,5,7,11,13,17,19,23,29):
        if generation(k):
            assert stat['nonunit deficient']==0
            assert stat['nonunit full']==(1<<((k-1)//2))-2
            assert stat['regular']==2
    for A,full in [(forbidden_example,True),(deficient_example,False)]:
        if A is not None:
            assert (finite_dim(A,L,4)==4) if full else finite_dim(A,L,L)>L
    if k==17:
        assert stat['nonunit deficient']==186
    print('k',k,'all normalized mirrors' if all_mirror else 'complementary halves only',
          dict(stat),'first nonunit full/deficient',forbidden_example,deficient_example,flush=True)

def direct_period(p,M):
    """All mirror A and T, all signs, exact integer lags. No rank or
    coprimality pruning. The rank test is applied only after enumeration."""
    n=2*p*M
    J=mask(2*p)
    summary=Counter()
    for A in mirrors(2*p):
        r=rank(A,2*p)
        unit=gcd(A,J)==1
        S=A*(mask(n)//J)
        stats=Counter()
        count=0
        for T in find_T(S,n):
            summary['mirror solutions']+=1
            U,V=S&~T,S&T
            if not U or not V:
                # A single row of support >1 cannot have constant norm.
                assert S.bit_count()>1
                continue
            for xy in enumerate_signs(U,V,n,stats):
                count+=1
        if count:
            assert unit==(r==2*p-1)
            if unit:
                summary['unit']+=count
            elif A in (J//3,2*(J//3)):
                summary['alternating']+=count
            elif A in (mask(p),mask(p)<<p):
                summary['p-runs']+=count
            else:
                assert not generation(p)
                summary['other']+=count
        summary['signs after parity']+=stats['parity assignments']
    if (p,M)==(5,4):
        assert summary=={'unit':1024,'alternating':2176,'mirror solutions':4208,
                         'signs after parity':1769472}
    print('direct period',p,M,dict(summary),flush=True)
    return summary

if __name__=="__main__":
    start=monotonic()
    for p,M in ((3,3),(3,4),(5,3),(5,4)):
        direct_period(p,M)
    for k in range(1,14):
        test_masks(k)
    test_masks(17)
    for k in (19,23,29):
        test_masks(k,False)
    print('seconds',round(monotonic()-start,3))
