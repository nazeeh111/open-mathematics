"""Universal coefficient checks in Z[X_0,...,X_8,t]/Phi_9(t)."""
from collections import Counter
from itertools import combinations_with_replacement as multisets
from math import comb


def cyclic(tuples):
    # Each tuple is (sorted monomial, exponent of t, integer coefficient).
    # First collect modulo t^9-1, then eliminate powers 6, 7 and 8.
    a=Counter()
    for m,r,c in tuples:
        k=r%9
        if k>=6:
            a[m,k-6]-=c
            a[m,k-3]-=c
        else:
            a[m,k]+=c
    return {k:v for k,v in a.items() if v}


def combine(*terms):
    return cyclic((m,r,c*d)for c,v in terms for (m,r),d in v.items())


def product(*factors):
    out={((),0):1}
    for p in factors:
        out=cyclic((tuple(sorted(m+n)),i+j,a*b)
                   for (m,i),a in out.items() for (n,j),b in p.items())
    return out


def linear(k):
    return cyclic(((i,),k*i,1)for i in range(9))


def divisible(v,m):
    assert not any(t%m for t in v.values())


def verify():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    y=linear(0)
    v=linear(3)
    p=product(v,linear(-3))
    q=cyclic(((i,j),0,1)for i in range(9)for j in range(i+1,9)if (i-j)%3)
    assert product(y,y)==combine((1,p),(3,q))
    z=product(linear(1),linear(4),linear(7))
    phi_v=cyclic(((i,i,i),3*i,1)for i in range(9))
    divisible(combine((1,z),(-1,phi_v)),3)
    u=product(*(linear(k) for k in (1,2,4,5,7,8)))
    assert all(i==0 for m,i in u)
    assert len(list(multisets(range(9),6)))==comb(14,6)==3003
    divisible(combine((1,u),(-1,product(y,y,p,p)),(3,product(q,q,q))),9)
    # Substitution t=1-L through degree two.  Each coefficient must
    # agree with its index reduced modulo three in characteristic three.
    for k in range(9):
        for j in range(3):
            assert (comb(k,j)-comb(k%3,j))%3==0
    import norms_nine_control
    norms_nine_control.check()
    print("Ninth-root norm congruences checked as polynomial identities.")


if __name__=='__main__':
    verify()
