"""Stress-test the use of D_A with Laurent coefficients and no D_B.
Also extract explicit controls for the mixed and rational-rank hypotheses.
"""
from columns import (mask,gcd,mirrors,span_kernel,rev,sites,parity,coset)
from rank import rank,finite_dim
from collections import Counter

def separate(A,L,width):
    generators=[rev(A,L)<<i for i in sites(A)]+[A<<(L-1-i) for i in sites(A)]
    assert len(generators)==L
    assert span_kernel(generators)[1]==[mask(L)]
    folded=[(z&mask(L))^(z>>L) for z in generators]
    assert span_kernel(folded)[1]==[mask(L)]
    basis=generators[:-1]
    count=L-1
    cols=[g<<(L*j) for j in range(2*width+1) for g in basis]
    goal=1<<(L*width+L-1)
    preimage,ker=span_kernel(cols,goal)
    assert not ker
    if preimage is None:
        return 'no lift',None
    h=[0]*(2*width+1)
    for i in sites(preimage):
        h[i//count]^=basis[i%count]
    bal=0
    for i,v in enumerate(h):
        if i!=width:
            bal^=v
    if bal==0:
        assert h[width]==1<<(L-1)
        assert not any(v for i,v in enumerate(h) if i!=width)
        return 'constant',None
    return 'alias excluded by tails',[(j-width,[i-L+1 for i in sites(z)]) for j,z in enumerate(h) if z]

def first_weak_example(M,B,v):
    J=mask(M)
    q=M&-M
    C=B^J
    base,ks,tests=parity(B,C,M)
    lags=[]
    for d in range(1,M):
        low=(B&(B>>d))|(C&(C>>d))
        if low:
            lags.append((d,low,low.bit_count()))
    def offcenter(u,w):
        return [(d,c-2*(((u>>d)^w)&lo).bit_count()) for d,lo,c in lags]
    assert not any(z%(2*q) for _,z in offcenter(v,v))
    for w in coset(base,ks):
        center=M-2*(v^w).bit_count()
        if center%q or any(z%(2*q) for _,z in offcenter(w,w)):
            continue
        terms=offcenter(v,w)+[(-d,z) for d,z in offcenter(w,v)]
        if all(z%q==0 for _,z in terms) and any(z%(2*q)!=0 for _,z in terms):
            print('weak mixed pair B,v,w',B,v,w,'center',center,'offcenter',sorted((d,z) for d,z in terms if z))
            print('diagonal v,w',[[(d,z) for d,z in offcenter(u,u) if z] for u in (v,w)])
            return
    print('no weak pair at this base')

if __name__=='__main__':
    for k in (1,3,5,7,9,11):
        L=2*k
        d=3
        hist=Counter()
        example=None
        for A in mirrors(L):
            if not A&1 or gcd(A,mask(L))!=1:
                continue
            status,alias=separate(A,L,d)
            hist[status]+=1
            if alias and not example:
                example=(A,alias)
        print('L',L,'outer powers',-d,d,dict(hist),'first alias',example,flush=True)
    for L,A in [(8,23),(10,155),(34,4618239)]:
        print('rank control',L,A,'sites',list(sites(A)),'gcd',gcd(A,mask(L)),'rank',rank(A,L),'finite kernel dimensions',[finite_dim(A,L,b) for b in (1,2,4,L)])
    first_weak_example(20,1023,8111)
