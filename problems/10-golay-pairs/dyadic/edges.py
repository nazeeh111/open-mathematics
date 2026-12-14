"""Unreduced autocorrelation controls for singleton inner support, M=2,
odd M and small even k. No assumptions on agreement or reflected masks
until the complete ordered Golay sets have been formed.
"""
from columns import mask,forward,backward,gcd,direct_pairs,span_kernel
from rank import rank
from collections import defaultdict
from functools import cache

@cache
def raw(n):
    rows=defaultdict(list)
    for u in range(1<<n):
        t=tuple((n-d)-2*(((u>>d)^u)&mask(n-d)).bit_count() for d in range(1,n))
        rows[t].append(u)
    pairs={(x,y) for c,xx in rows.items() for x in xx for y in rows.get(tuple(-v for v in c),())}
    assert pairs==set(direct_pairs(n))
    return pairs

if __name__=='__main__':
    for n in range(4,17,2):
        allpairs=raw(n)
        for L in range(2,n,2):
            if n%L:
                continue
            M=n//L
            target=set()
            repeated=0
            for x,y in allpairs:
                S=mask(n)^x^y
                A=S&mask(L)
                if S==A*(mask(n)//mask(L)):
                    repeated+=1
                    unit=gcd(A,mask(L))==1
                    assert unit==(rank(A,L)==L-1)
                    if unit:
                        target.add((x,y))
            if L%4==2:
                made=forward(L,M)
                recovered=set().union(*backward(L,M).values())
                assert target==set(made)==recovered
            print('raw',n,L,M,'all',len(allpairs),'periodic',repeated,'unit',len(target))
    L,A=34,4618239
    J=mask(L)
    cols=[(A^(J if A>>(i%L)&1 else 0))<<i for i in range(2*L)]
    ker=span_kernel(cols)[1]
    Z=next(z for z in ker if (z&J) not in (0,J) or (z>>L) not in (0,J))
    value=0
    for i,col in enumerate(cols):
        if Z>>i & 1:
            value^=col
    assert value==0
    print('p=17 nonconstant two-block kernel element',Z,'blocks',Z&J,Z>>L)
