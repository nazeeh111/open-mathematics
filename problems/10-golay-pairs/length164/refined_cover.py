"""Compute a sufficient weighted cover after the length-164 half-selector exclusions."""
from collections import Counter
from functools import lru_cache
from itertools import product as choices
from count164 import div_count,weight,min_cover
from central_control import mirror_base_flips
from even_factors import factors_squarefree,quotient
from golay_support import product,remainder
import json

P=41
J=(1<<(4*P))-1
F,G=sorted(factors_squarefree((1<<P)-1))


@lru_cache(None)
def divisible(e,a,b):
    count=div_count(P,e,a,b)
    if not count:
        return {}
    d=1
    for atom in [3]*e+[F]*a+[G]*b:
        d=product(d,atom)
    origin,ds=mirror_base_flips(quotient(J,d))
    residues={remainder(product(origin,d),255)}
    for v in ds:
        q=remainder(product(d,v),255)
        residues |= {s^q for s in residues}
    assert count==1<<len(ds) and count%len(residues)==0
    return dict.fromkeys(residues,count//len(residues))


def exact(e,a,b):
    out=Counter()
    for i,j,k in choices((0,1),repeat=3):
        sign=(-1)**(i+j+k)
        for s,n in divisible(e+i,a+j,b+k).items():
            out[s]+=sign*n
    assert all(x>=0 for x in out.values()) and sum(out.values())==weight(P,(e,a,b))
    return {s:n for s,n in out.items() if n}


def possible(u,v):
    _,a,b,s=u
    _,x,y,t=v
    if a+x<4 or b+y<4:return False
    if (a==4 and y==4) or (b==4 and x==4):
        projected_v=remainder(s,17)&remainder(t,17)
        return remainder(product(s,t)^product(J,projected_v),255)==0
    return True


if __name__=='__main__':
    weights={}
    for e,a,b in choices((1,2),range(5),range(5)):
        if min(a,b)>=2 or max(a,b)<3:continue
        for s,n in exact(e,a,b).items():weights[(e,a,b,s)]=n
    edges=[(u,v) for u in weights for v in weights if u[0]==1 and v[0]==2 and possible(u,v)]
    cover,cost=min_cover(list(weights),edges,weights)
    print(json.dumps(dict(cost=cost,edge_classes=len(edges),selected=sorted(cover))))
