"""An exact decoder for rational sensors in small dimensions.

Input rows are integer vectors divided by a common positive integer divisor.
Assume a signal in the Euclidean unit ball, so each true amplitude is at
most one. A rational amplitude error budget applies before clipping and
nearest-level rounding on [0,1] with L intervals. Keeping the amplitude cap,
the decoder drops the norm constraint to enclose the larger closed cell.
Runtime grows exponentially with the number of signal coordinates.
"""
from fractions import Fraction as F
from itertools import combinations,product
from pathlib import Path
import argparse
from cell import dot,norm,read,save,need,directions


def add(x,y):
    return tuple(u+v for u,v in zip(x,y,strict=True))


def sub(x,y):
    return tuple(u-v for u,v in zip(x,y,strict=True))


def scale(a,x):
    return tuple(a*u for u in x)


def solve(matrix,rhs):
    a = [list(map(F,row))+[F(r)] for row,r in zip(matrix,rhs,strict=True)]
    for i in range(len(a)):
        j = next((j for j in range(i,len(a)) if a[j][i]),None)
        if j is None:
            return None
        a[i],a[j] = a[j],a[i]
        a[i] = scale(1/a[i][i],a[i])
        for k in range(len(a)):
            if k!=i:
                a[k] = sub(a[k],scale(a[k][i],a[i]))
    return tuple(row[-1] for row in a)


def planes(a,bands,cut=None):
    """Enumerate vertices without looping through all 2**n sign vectors."""
    n,m = len(a),len(a[0])
    span = m if cut is None else m-1
    points = set()
    for ids in combinations(range(n),span):
        sides = [sorted(set([s*b for b in bands[i] for s in (-1,1)])) for i in ids]
        rows = [a[i] for i in ids]
        if cut is not None:
            rows.append(cut)
        for rhs in product(*sides):
            y = solve(rows,rhs if cut is None else rhs+(0,))
            if y is not None and all(lo<=abs(dot(r,y))<=hi for r,(lo,hi) in zip(a,bands,strict=True)):
                points.add(y)
    return points


def circumsphere(points):
    x = points[0]
    steps = [sub(z,x) for z in points[1:]]
    coeff = solve([[dot(v,w) for w in steps] for v in steps],[norm(v)/2 for v in steps])
    if coeff is None or min((1-sum(coeff),)+coeff)<0:
        return None
    z = x
    for c,d in zip(coeff,steps,strict=True):
        z = add(z,scale(c,d))
    return z,norm(sub(x,z)),(1-sum(coeff),)+coeff


def small_ball(pool):
    for k in range(1,min(len(pool),len(pool[0])+1)+1):
        for selected in combinations(pool,k):
            result = circumsphere(selected)
            if result is None:
                continue
            z,t,w = result
            if all(norm(sub(z,v))<=t for v in pool):
                return z,t,selected,w
    raise ArithmeticError("missing support")


def enclosing(points):
    support = (min(points),)
    center,r2,support,weights = small_ball(support)
    while True:
        d,x = max((norm(sub(center,v)),v) for v in points)
        if d<=r2:
            return center,r2,support,weights
        centernew,rnew,suppnew,wnew = small_ball(support+(x,))
        need(rnew>r2,"strict progress")
        center,r2,support,weights = centernew,rnew,suppnew,wnew


def bands(data):
    rows = directions(data)
    den,L,q = data["divisor"],data["L"],data["codes"]
    u = data.get("error",[0,1])
    need(type(den) is int and den>0 and all(norm(v)<=den*den for v in rows),"row cap")
    need(type(L) is int and L>=1 and type(q) is list and len(q)==len(rows) and
         all(type(i) is int and 0<=i<=L for i in q),"codes")
    need(type(u) is list and len(u)==2 and all(type(x) is int for x in u)
         and u[1]>0 and u[0]>=0,"nonnegative error")
    eps = F(*u)
    pieces = [(den*max(F(0),F(2*i-1,2*L)-eps),
               den*min(F(1),F(2*i+1,2*L)+eps)) for i in q]
    return rows,pieces


def frac(x):
    return [x.numerator,x.denominator]


def run(data):
    rows,pieces = bands(data)
    n,m = len(rows),len(rows[0])
    H2 = F(0)
    for indices in combinations(range(n),m):
        block = [rows[i] for i in indices]
        for signs in product((-1,1),repeat=m-1):
            z = solve(block,signs+(1,))
            need(z is not None,"requires full spark")
            H2 = max(H2,norm(z)*data["divisor"]**2)
    vertices = planes(rows,pieces)
    need(bool(vertices),"empty closed relaxation")
    u = max(vertices,key=lambda x:(norm(x),x))
    oriented = {x for x in vertices if dot(x,u)>=0}
    if norm(u):
        oriented.update(planes(rows,pieces,u))
    center,r2,support,w = enclosing(oriented)
    width = max((y-x)/data["divisor"] for x,y in pieces)
    bound = 3*H2*width**2/4
    need(r2<=bound,"radius comparison")
    def vector(x):
        return [frac(y) for y in x]
    return {"format":"oriented-ball-v1","signal":vector(center),
            "radius_squared":frac(r2),"uniform_squared":frac(bound),
            "axis":vector(u),"vertices":len(oriented),
            "support":[vector(x) for x in support],"weights":vector(w)}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("source",type=Path)
    ap.add_argument("output",type=Path)
    a = ap.parse_args()
    r = run(read(a.source))
    save(r,a.output)
    print("Decoder output as rational pairs",r["signal"])
    print("Squared radius for this reading",r["radius_squared"])
    print("Squared general upper bound using cell width",r["uniform_squared"])


if __name__=="__main__":
    main()
