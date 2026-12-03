"""Exact quotient certificates for slotwise changes of both internal factors."""
from itertools import permutations, product
from mixed_pool import ROOT, SEEDS
from flips import load
from paired_space import insert


def flattened_pair(u,v):
    return [a*b for a in u for b in v]


def check(terms,a,b):
    residual={}
    anchors=[]
    for (u,v,w),scale in terms:
        # Different rational shear parameters may be chosen for the two sides.
        du=[-u[4*i+b] if j==a else 0 for i,j in product(range(4),repeat=2)]
        dv=[v[4*a+j] if i==b else 0 for i,j in product(range(4),repeat=2)]
        for left,right in ((du,v),(u,dv),(du,dv)):
            insert(flattened_pair(left,right),residual)
        anchors.append(flattened_pair(u,v))
    d=len(residual)
    for row in anchors:
        insert(row,residual)
    return d,len(residual)-d


if __name__=='__main__':
    for seed in SEEDS:
        terms=load(ROOT/seed)
        for a,b in permutations(range(4),2):
            d,added=check(terms,a,b)
            assert (d,added)==(44,48)
            print(seed,a,b,'perturbation rank',d,'anchor rank modulo perturbations',added,flush=True)
