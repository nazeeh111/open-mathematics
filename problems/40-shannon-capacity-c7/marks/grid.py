"""Enclose the preliminary weights without taking roots of huge integers."""
from collections import Counter
from math import isqrt,prod
from raw import STANDARD,DEN,check,DIRECTIONS
from weights import G,spans,TYPES


def enclose(layout,blocks,plain,joint,a=STANDARD,b=DEN):
    # The tables are polynomials in (b/a)^5 with nonnegative coefficients.
    # Interval endpoints on the large grid are rounded towards the exterior.
    # Normalized weights use grid S, published truncations use grid G.
    check(a>3*b>0,'rate lower estimate')
    S=10**104
    R=10**350
    powers=[[R],[R]]
    for d in range(60):
        for i,t in enumerate(powers):
            t.append((t[-1]*b**5+i*(a**5-1))//a**5)
    def run(up):
        def bound(p,k):
            check(all(0<=j<=k and v>0 for j,v in p.items()),'polynomial')
            x=sum(n*powers[up][j] for j,n in p.items())
            return (x+up*(R//S-1))//(R//S)
        loc=[{s:bound(p,30-spans(s)) for s,p in x.items()} for x in blocks]
        sides=[bound(p,30) for p in plain]
        joint_table={w:{tuple(zip(w,s,strict=True)):bound(p,sum(w)) for s,p in r.items()}
                     for w,r in joint.items()}
        d=Counter()
        for i,j in layout['rows']:
            for sig,l in loc[i].items():d[sig]+=l*sides[j]
        raw={s:d[s,] for s in TYPES}
        pairs=sorted({(s[0],s[1][0]) for s in d if len(s)==2})
        for s,k in pairs:
            # S times four factors of S^2, so divide by S before
            # taking the fourth root, returning to units of S^2.
            x=sum(p*prod(d[s,t] for t in word)
                  for word,p in joint_table[(k,)*4].items())
            w=isqrt(isqrt(x//S))
            # Mira floors the root before removing a^(5*(60-s[0])).
            # Its loss is less than one S^-2 unit.
            check(a**(5*(60-s[0]))>S*S and w>1,'fourth root resolution')
            raw[s]+=w+(1 if up else -1)
        raw[()]=d[()]
        c={s:q//(S*S//G) for s,q in raw.items()}
        h={w:{s:p//(S//G) for s,p in row.items()} for w,row in joint_table.items()}
        m=[{s:p//(S//G) for s,p in row.items()} for row in loc]
        return c,h,m,pairs
    answer=run(0)
    check(answer==run(1),'ambiguous grid truncation')
    c=answer[0]
    check(min(c.values())>0 and c[()]<G,'anchor bounds')
    return answer
