"""Independent finite equality audit by determinants and Fourier--Motzkin elimination.

Use for small m and L. Scans all allowed integer centers, all maximizing
blocks and all endpoint codes. It does not import the saturation search.
"""
from fractions import Fraction as Q
from itertools import permutations, combinations, product
from math import floor
from pathlib import Path
import argparse
import json


def check(test,message):
    if not test:
        raise ValueError(message)


def dot(x,y):
    return sum(p*q for p,q in zip(x,y,strict=True))


def apply(a,x):
    return [dot(row,x) for row in a]


def det(x):
    n = len(x)
    from math import prod
    return sum((-1)**sum(p[i]>p[j] for i,j in combinations(range(n),2))*
               prod(x[i][h] for i,h in enumerate(p)) for p in permutations(range(n)))


def inverse(a):
    d = det(a)
    check(d!=0,"singular matrix")
    return [[(-1)**(i+j)*det([[v for q,v in enumerate(row) if q!=i]
             for k,row in enumerate(a) if k!=j])/d for j in range(len(a))]
             for i in range(len(a))]


def feasible(ineq,m):
    """Eliminate variables from sum a_i z_i + b >= 0, with b last."""
    for _ in range(m):
        plus,minus,flat = [],[],set()
        for row in ineq:
            h,r = row[0],row[1:]
            if h==0:
                flat.add(r)
            else:
                (plus if h>0 else minus).append(tuple(q/abs(h) for q in r))
        ineq = flat | {tuple(x+y for x,y in zip(u,v,strict=True)) for u in plus for v in minus}
    return all(t[0]>=0 for t in ineq)


def verify(data,out):
    check(type(data) is dict and type(out) is dict,"objects")
    raw = data.get("rows")
    check(type(raw) is list and raw and type(raw[0]) is list,"directions")
    m = len(raw[0])
    n = 2*m-1
    check(m>=2 and len(raw)==n,"shape")
    def convert(x,den,r):
        check(type(den) is int and den>0 and type(x) is list and len(x)==r and
              all(type(row) is list and len(row)==m and
                  all(type(z) is int for z in row) for row in x),"integer matrix")
        return [[Q(z,den) for z in row] for row in x]
    a = convert(raw,data.get("divisor"),n)
    identity = [[int(i==j) for i in range(m)] for j in range(m)]
    g = convert(data.get("metric",identity),data.get("metric_divisor",1),m)
    check(all(g[i][j]==g[j][i] for i,j in combinations(range(m),2)) and
          all(det([row[:i] for row in g[:i]])>0 for i in range(1,m+1)),"signal metric")
    gi = inverse(g)
    check(all(dot(row,apply(gi,row))<=1 for row in a),"row cap")
    def norm(x):
        return dot(x,apply(g,x))

    keys = {"format","intervals","H_squared","closed_candidates","saturated","witness"}
    check(set(out)==keys and out["format"]=="grid-equality-v1","format")
    L = out["intervals"]
    check(type(L) is int and L>=1 and type(out["closed_candidates"]) is int and
          type(out["saturated"]) is bool,"intervals or counts")
    vals = []
    for b in combinations(range(n),m):
        bi = inverse([a[i] for i in b])
        for signs in product((-1,1),repeat=m-1):
            s = (1,)+signs
            vals.append((norm(apply(bi,s)),b,bi,s))
    H = max(t[0] for t in vals)
    check(repr(out["H_squared"])==repr([H.numerator,H.denominator]),"limit")

    def tests(x,c):
        constraints = []
        for row,k in zip(a,c,strict=True):
            v = dot(row,x)
            check(v!=0,"zero endpoint")
            sign = 1 if v>0 else -1
            if 2*abs(v)==2*k-1:
                constraints.append(tuple(sign*y for y in row)+(Q(0),))
            if 2*abs(v)==2*k+1:
                constraints.append(tuple(-sign*y for y in row)+(Q(-1),))
        if norm(x)==L**2 and any(t[-1] for t in constraints):
            constraints.append(tuple(-q for q in apply(g,x))+(Q(-1),))
        return constraints

    def allowed(v):
        k = floor(v+Q(1,2))
        return {j for j in (k-1,k) if 0<=j<=L and 2*abs(v-j)<=1}

    count = hits = 0
    witness = out["witness"]
    checked = False
    for h,b,bi,s in vals:
        if h<H:
            continue
        for center in product(range(1-L,L),repeat=m):
            if center[0]<=0 or 0 in center or 4*norm(apply(bi,center))<H:
                continue
            pts = [apply(bi,[p+Q(r*q,2) for p,q in zip(center,s,strict=True)]) for r in (1,-1)]
            if any(norm(x)>L**2 for x in pts):
                continue
            pairs = [[abs(dot(row,x)) for x in pts] for row in a]
            for c in product(*(allowed(u)&allowed(v) for u,v in pairs)):
                count += 1
                if not all(feasible(tests(x,c),m) for x in pts):
                    continue
                hits += 1
                if witness is None:
                    continue
                check(type(witness) is dict and set(witness)=={"block","sign","center","codes","plus","minus"},
                      "witness fields")
                if not all(repr(witness[key])==repr(list(q)) for key,q in zip(
                        ("block","sign","center","codes"),(b,s,center,c),strict=True)):
                    continue
                for x,key in zip(pts,("plus","minus"),strict=True):
                    v = witness[key]
                    check(type(v) is list and len(v)==m and all(type(t) is list and len(t)==2 and
                          all(type(w) is int for w in t) and t[1]>0 for t in v),"direction")
                    step = apply(bi,[Q(*t) for t in v])+[1]
                    check(all(dot(row,step)>=0 for row in tests(x,c)),"invalid direction")
                checked = True
    check(count==out["closed_candidates"],"closed candidates")
    check(out["saturated"]==(hits>0),"saturation")
    check(checked if hits else witness is None,"witness")
    return count,hits


if __name__=="__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("source",type=Path)
    p.add_argument("record",type=Path)
    a = p.parse_args()
    print("Verified. Closed and viable counts",*verify(json.loads(a.source.read_text()),
                                                        json.loads(a.record.read_text())))
