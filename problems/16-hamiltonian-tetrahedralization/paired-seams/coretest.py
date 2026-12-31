"""Three normalized types of the seven-site convex residual core."""
from independent import Hull,affine,unit,vec,cells,passage,combinations,F,Counter
from itertools import product

def core(mu,nu):
    # p,a,b,x as basis, c = mu p - alpha a + x, q = nu p - beta a + r.
    p,a,b,x=unit
    r=vec((1,a),(1,b),(-1,x))
    c=vec((5*mu,p),(-1,a),(5,x))
    q=vec((5*nu,p),(-1,a),(5,r))
    # Pick a common affine chart preserving all labels.
    H=Hull({label:(row[0],row[1],row[2],sum(row))for label,row in
            dict(p=p,a=a,b=b,x=x,c=c,q=q,r=r).items()})
    assert H.facets==set(cells("paxc parq axbr bcx bqr pbc pbq"))
    initial=cells("pxab pxbc prab prbq")
    H.verify(initial)
    # Enumerate every maximal compatibility clique unrestricted at the
    # three quadrilaterals, then read off the chosen boundary.
    cand=[z for z in map(frozenset,combinations(sorted(H.V),4)) if H.size(z)]
    G={z:{u for u in cand if u!=z and H.fits(u,z)} for z in cand}
    counts=Counter()
    wins=Counter()
    def extend(A,B,C):
        if not B and not C:
            if sum(map(H.size,A))!=H.vol:return
            E=H.verify(A)
            flags=[]
            for left,right in [("pax pcx","pac acx"),("pra pqr","pqa arq"),("abx abr","axr bxr")]:
                low=set(cells(left))
                high=set(cells(right))
                assert E&(low|high) in (low,high)
                flags.append(int(high<=E))
            key=tuple(flags)
            i,j,k=key
            contacts=cells("pbc "+("acx"if i else "pcx")+" pbq "+("arq" if j else "pqr"))
            counts[key]+=1
            if passage(A,contacts):wins[key]+=1
            return
        pivot=max(B|C,key=lambda t:len(B&G[t]))
        for z in B-G[pivot]:
            extend(A+(z,),B&G[z],C&G[z])
            B.remove(z)
            C.add(z)
    extend((),set(cand),set())
    print('U',mu,'L',nu,'all boundaries',sum(counts.values()),'joins',sum(wins.values()))
    for k in product(range(2),repeat=3):print(k,counts[k],wins[k])
    assert not wins
    assert sum(counts.values())==(22 if mu==nu else 25)
    return counts


if __name__=='__main__':
    C=core(1,1)
    A=core(2,1)
    B=core(1,2)
    assert all(B[j,i,k]==n for (i,j,k),n in A.items())
