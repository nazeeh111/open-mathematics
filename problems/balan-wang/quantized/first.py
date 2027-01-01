"""Find the first grid where L times the full diameter equals H.

Use rational rows in a rational positive definite signal metric. The search
uses reversed ties on the remaining rows of each maximizing block. It
enumerates a bounded-width tube of integer centers, with no linear solver
for endpoint feasibility. Running time can still be large if denominators
or the number of rows are large. --through L tests only the prefix 1,...,L.
"""
import argparse
from fractions import Fraction as F
from itertools import product
from math import isqrt, floor, ceil, gcd, lcm, prod
from pathlib import Path
from cell import need, read, save, dot
from decode import add, sub, scale, solve
from saturate import maximizing, model, form, eye


def up(x):
    """Exact ceiling of the square root of a nonnegative rational."""
    need(x>=0,"nonnegative square")
    k = isqrt(x.numerator//x.denominator)
    return k+(k*k<x)


def strip(out,s):
    """Choose the thinnest coordinate description with a certified radius."""
    m = len(s)
    b = [abs(dot(c,s))/2 for c in out]
    need(all(x>F(1,2) for x in b),"outside strict gap")
    dist = [abs(z-F(1,2)-floor(z)) for z in b]
    candidates = []
    for j in range(m):
        c = [row[:j]+row[j+1:] for row in out]
        v = solve(c,[-row[j] for row in out])
        need(v is not None,"nonzero kernel coordinates")
        columns = [solve(c,e) for e in eye(m-1)]
        radii = tuple(dot([abs(z) for z in r],dist) for r in zip(*columns))
        cost = prod(1+floor(2*r) for r in radii)
        candidates.append((cost,j,v,radii))
    return min(candidates)[1:]


def initial(j,v,w,s,h2):
    """Bound the first grid by an integer multiple of an exact kernel vector."""
    den = lcm(*(x.denominator for x in v))
    n = [int(x*den) for x in v]
    n.insert(j,den)
    n = scale(F(1,gcd(*n)),n)
    n = scale(up(h2/(4*form(w,n))),n)
    return ceiling(n,w,s)


def ceiling(n,w,s):
    u = scale(F(1,2),s)
    return up(max(form(w,add(n,u)),form(w,sub(n,u))))


def fits(out,n,s):
    # b is the response half-width, d the absolute response of the center.
    for v in out:
        b,d = abs(dot(v,s))/2,abs(dot(v,n))
        if d>F(1,2) or ceil(b-d-F(1,2))!=ceil(b+d-F(1,2)):
            return False
    return True


def first(data,through=None):
    need(through is None or type(through) is int and through>0,"positive interval limit")
    a,g = model(data)
    h2,choices = maximizing(a,g)
    plans = []
    for ids,s,rows,w in choices:
        out = [u for i,u in enumerate(rows) if i not in ids]
        j,v,radii = strip(out,s)
        plans.append((initial(j,v,w,s,h2),j,v,radii,out,w,ids,s))
    best = min(p[0] for p in plans)
    limit = min(through,best) if through is not None else best
    witness = None
    bound = limit
    for _,j,v,radii,out,w,ids,s in plans:
        for t in range(1,limit):
            if t>=bound:
                break
            intervals = []
            for x,e in zip(v,radii,strict=True):
                lo = max(1-bound,ceil(t*x-e))
                hi = min(bound-1,floor(t*x+e))
                intervals.append(range(lo,hi+1))
            for coords in product(*intervals):
                if 0 in coords:
                    continue
                n = coords[:j]+(t,)+coords[j:]
                if 4*form(w,n)<h2 or not fits(out,n,s):
                    continue
                L = ceiling(n,w,s)
                if L<=bound:
                    witness = {"block":list(ids),"sign":list(s),"center":list(n)}
                    bound = L-1
    need(witness is not None or limit<best,"kernel bound")
    return {"format":"first-grid-v1","through":through,
            "first":None if witness is None else bound+1,"witness":witness}


if __name__=="__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("source",type=Path)
    p.add_argument("output",type=Path)
    p.add_argument("--through",type=int,help="test at most this many grid intervals")
    a = p.parse_args()
    r = first(read(a.source),a.through)
    save(r,a.output)
    if r["first"] is None:
        print("No equality through",a.through,"intervals")
    else:
        print("First interval count reaching equality",r["first"])
