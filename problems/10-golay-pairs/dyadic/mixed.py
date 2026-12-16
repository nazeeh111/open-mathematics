"""Exhaust the signed-column implications at the tested outer widths.
Uses no candidate lists from the product construction.
"""
from columns import mask,mirrors,parity,rev,coset,gcd
from collections import Counter
from time import monotonic

def mixed(M):
    q=M&-M
    r=M//q
    J=mask(M)
    stats=Counter()
    example=None
    for B in mirrors(M):
        C=B^J
        if q>=4:
            assert gcd(B,J)!=1
        stats['outer masks']+=1
        base,ks,tests=parity(B,C,M)
        if base is None:
            continue
        diagonal=[]
        for z in coset(base,ks):
            stats['diagonal mod4']+=1
            # For two terms parity already forces zero. On the remaining
            # lags the ordinary correlation equals twice the deviation below.
            vals=[2*(half-(((z>>d)^z)&L).bit_count()) for d,L,half in tests]
            if any(x%q for x in vals):
                continue
            stats['diagonal mod q']+=1
            assert (sum(vals)//q - (1-r)//2)%2==0
            if any(x%(2*q) for x in vals):
                continue
            stats['diagonal mod 2q']+=1
            if not any(vals):
                stats['exact diagonal']+=1
            elif example is None:
                example=(B,z,[(d,x) for (d,_,_),x in zip(tests,vals) if x])
            diagonal.append(z)
        if not diagonal:
            continue
        stats['nonempty masks']+=1
        lags=[]
        for d in range(1,M):
            low=(B&(B>>d))|(C&(C>>d))
            if low:
                lags.append((d,low,low.bit_count()))
        lags.sort(key=lambda t:t[2])
        for v in diagonal:
            actual=set()
            perp=rev(v,M)^B
            expected={v,J^v,perp,J^perp}
            assert len(expected)==4
            for w in diagonal:
                stats['mixed tested']+=1
                center=M-2*(v^w).bit_count()
                if center%q:
                    continue
                strong=True
                for d,lo,cnt in lags:
                    p=cnt-2*(((v>>d)^w)&lo).bit_count()
                    m=cnt-2*(((w>>d)^v)&lo).bit_count()
                    if p%q or m%q:
                        break
                    if p%(2*q) or m%(2*q):
                        strong=False
                else:
                    stats['mixed mod q']+=1
                    if strong:
                        stats['mixed strong']+=1
                        chosen=v if (center//q)%2 else perp
                        assert w==chosen or w==J^chosen
                        actual.add(w)
            assert actual==expected
    if M==20:
        assert stats['nonempty masks']==24 and stats['diagonal mod 2q']==4160
        assert stats['mixed tested']==1311744 and stats['mixed mod q']==139520
        assert stats['mixed strong']==16640 and stats['exact diagonal']==1088
    print(M,dict(stats),'nonconstant example B,z,positive lags',example,flush=True)

if __name__=="__main__":
    start=monotonic()
    for n in (4,8,12,16,20):
        mixed(n)
    print('seconds',round(monotonic()-start,3))
