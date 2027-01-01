"""Decide L * D_L = H for a fixed grid using exact rational arithmetic.

Inputs are a rational row matrix M and a positive definite rational matrix
G for the squared signal norm. If G = R^T R this represents the ordinary
Euclidean problem with rows M R^(-1). No square roots are needed. This is
an exhaustive method for small examples. The search in L is not polynomial
in its bit length.
"""
import argparse
from fractions import Fraction as F
from itertools import combinations,product
from math import ceil,floor
from pathlib import Path

from cell import directions,dot,need,read,save
from decode import add,scale,solve,sub

HERE = Path(__file__).resolve().parent


def eye(m):
    return tuple(tuple(int(i==j) for j in range(m)) for i in range(m))


def apply(a,y):
    return tuple(dot(row,y) for row in a)


def model(d):
    raw = directions(d)
    m = len(raw[0])
    den,div = d.get("divisor"),d.get("metric_divisor",1)
    need(all(type(h) is int and h>0 for h in (den,div)),"divisors")
    g = d.get("metric",list(map(list,eye(m))))
    need(type(g) is list and len(g)==m and all(type(u) is list and
         len(u)==m and all(type(x) is int for x in u) for u in g),"metric")
    need(all(g[i][j]==g[j][i] for i in range(m) for j in range(i)),"symmetry")
    a = tuple(tuple(F(x,den) for x in row) for row in raw)
    G = tuple(tuple(F(x,div) for x in row) for row in g)
    # Schur complements with exact positive pivots.
    work = G
    for _ in range(m):
        need(work[0][0]>0,"positive definite signal metric")
        work = tuple(sub(row[1:],scale(row[0]/work[0][0],work[0][1:])) for row in work[1:])
    need(all(dot(row,solve(G,row))<=1 for row in a),"row cap")
    return a,G


def form(g,y):
    return dot(y,apply(g,y))


def maximizing(a,g):
    """Yield all maximizing blocks with one representative for each pair of signs."""
    m = len(a[0])
    choices = []
    best = F(0)
    for ids in combinations(range(len(a)),m):
        b = tuple(a[i] for i in ids)
        columns = [solve(b,e) for e in eye(m)]
        need(all(y is not None for y in columns),"full spark")
        # Rows in B coordinates and squared norm in the same coordinates.
        rows = tuple(tuple(dot(row,z) for z in columns) for row in a)
        w = tuple(tuple(dot(y,apply(g,z)) for z in columns) for y in columns)
        for s0 in product((1,-1),repeat=m-1):
            s = (1,)+s0
            h = form(w,s)
            if h>best:
                choices = []
                best = h
            if h==best:
                choices.append((ids,s,rows,w))
    return best,choices


def direction(rows,g,L,c,x):
    """An active upper face must be left strictly. The other active faces
    need only be respected. A nontrivial move on the sphere goes inward.
    """
    inequalities = []
    for a,k in zip(rows,c,strict=True):
        u = dot(a,x)
        need(u!=0,"nonzero endpoint")
        a1 = a if u>0 else scale(-1,a)
        if 2*abs(u)==2*k-1:
            inequalities.append((a1,0))
        if 2*abs(u)==2*k+1:
            inequalities.append((scale(-1,a1),1))
    if not any(b for _,b in inequalities):
        return (F(0),)*len(x)
    if form(g,x)==L*L:
        inequalities.append((scale(-1,apply(g,x)),1))
    # B contributes a signed coordinate basis. Thus this system has
    # no lines, and every nonempty feasible polyhedron has a vertex.
    for active in combinations(inequalities,len(x)):
        v = solve(*zip(*active))
        if v is not None and all(dot(a,v)>=b for a,b in inequalities):
            return v
    return None


def codes(rows,x,y,L):
    ranges = []
    for a in rows:
        u,v = sorted((abs(dot(a,x)),abs(dot(a,y))))
        low,high = max(0,ceil(v-F(1,2))),min(L,floor(u+F(1,2)))
        if low>high:
            return
        ranges.append(range(low,high+1))
    yield from product(*ranges)


def result(model_data,L):
    need(type(L) is int and L>0,"positive interval count")
    a,g = model(model_data)
    m = len(g)
    h2,choices = maximizing(a,g)
    def vector(y):
        return [[v.numerator,v.denominator] for v in y]
    closed = 0
    witness = None
    for ids,s,rows,w in choices:
        d = set(ids)
        need(all(abs(dot(row,s))>1 for i,row in enumerate(rows) if i not in d),"strict gap")
        delta = scale(F(1,2),s)
        # Fix the sign of the first coordinate of the integer center.
        # Reversing it and all other coordinates exchanges the two
        # endpoints up to global signs.
        for t in product(range(1,L),*(range(1-L,L) for _ in range(m-1))):
            if 0 in t or 4*form(w,t)<h2:
                continue
            x,y = add(t,delta),sub(t,delta)
            if max(form(w,x),form(w,y))>L*L:
                continue
            for c in codes(rows,x,y,L):
                closed += 1
                if witness is not None:
                    continue
                v = direction(rows,w,L,c,x)
                u = direction(rows,w,L,c,y)
                if v is not None and u is not None:
                    witness = {"block":list(ids),"sign":list(s),"center":list(t),
                               "codes":list(c),"plus":vector(v),"minus":vector(u)}
    return {"format":"grid-equality-v1","intervals":L,"H_squared":[h2.numerator,h2.denominator],
            "closed_candidates":closed,"saturated":witness is not None,"witness":witness}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("source",type=Path)
    p.add_argument("output",type=Path)
    p.add_argument("--intervals",type=int,required=True)
    a = p.parse_args()
    data = result(read(a.source),a.intervals)
    save(data,a.output)
    print("Closed candidates",data["closed_candidates"])
    print("L times diameter equals H",data["saturated"])


if __name__=="__main__":
    main()
