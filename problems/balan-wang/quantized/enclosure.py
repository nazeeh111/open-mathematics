"""Verify an oriented-ball certificate by signed cells and Cramer's rule.

Use this independent (exponential) replay in small dimensions only.
"""
from fractions import Fraction as F
from itertools import combinations,product
from pathlib import Path
import argparse
import json


def check(a,msg):
    if not a:
        raise ValueError(msg)


def rat(x):
    check(type(x) is list and len(x)==2 and all(type(t) is int for t in x) and x[1]>0,
          "rational pair")
    return F(*x)


def det(rows):
    if not rows:
        return F(1)
    return sum((-1)**k*t*det(tuple(r[:k]+r[k+1:] for r in rows[1:]))
               for k,t in enumerate(rows[0]) if t)


def cramer(rows,values):
    p = det(rows)
    if not p:
        return None
    return tuple(det(tuple(r[:j]+(q,)+r[j+1:] for r,q in zip(rows,values,strict=True)))/p
                 for j in range(len(rows)))


def ip(x,y):
    return sum(a*b for a,b in zip(x,y,strict=True))


def distance(x,y):
    return sum((a-b)**2 for a,b in zip(x,y,strict=True))


def verify(data,out):
    check(type(data) is dict and all(k in data for k in ("rows","divisor","codes","L")),"input")
    a,D,q,L = [data[k] for k in ("rows","divisor","codes","L")]
    e = rat(data.get("error",[0,1]))
    check(type(a) is list and a and type(a[0]) is list and type(D) is int and D>0 and
          type(L) is int and L>0 and e>=0,"parameters")
    n,m = len(a),len(a[0])
    check(n==2*m-1 and m>=2 and type(q) is list and len(q)==n and
          all(type(t) is int and 0<=t<=L for t in q),"grid")
    check(all(type(r) is list and len(r)==m and all(type(z) is int for z in r)
              and 0<ip(r,r)<=D*D for r in a),"rows")
    a = [tuple(F(x,D) for x in r) for r in a]
    b = [(max(F(0),F(2*t-1,2*L)-e),min(F(1),F(2*t+1,2*L)+e)) for t in q]
    check(type(out) is dict and set(out)=={"format","signal","radius_squared","uniform_squared",
          "axis","vertices","support","weights"} and out["format"]=="oriented-ball-v1","output")
    def vector(x):
        check(type(x) is list and len(x)==m,"vector")
        return tuple(map(rat,x))
    u,z = map(vector,(out["axis"],out["signal"]))
    r2 = rat(out["radius_squared"])
    check(type(out["vertices"]) is int and out["vertices"]>0,"vertex count")
    H2 = F(0)
    for mat in combinations(a,m):
        check(det(mat)!=0,"full spark")
        for s in product((-1,1),repeat=m):
            v = cramer(mat,s)
            H2 = max(H2,ip(v,v))
    check(r2<=rat(out["uniform_squared"])==3*H2*max(y-x for x,y in b)**2/4,"uniform bound")
    pts = set()
    for signs in product((-1,1),repeat=n):
        forms = [tuple(s*x for x in row) for row,s in zip(a,signs,strict=True)]
        # Append a boundary for the chosen orientation, keeping only
        # vertices on the nonnegative side.
        for ids in combinations(range(n+1),m):
            lin = tuple((forms+[u])[i] for i in ids)
            if not det(lin):
                continue
            for values in product(*[(b+[(0,)])[i] for i in ids]):
                v = cramer(lin,values)
                if ip(v,u)<0 or any(not (lo<=ip(x,v)<=hi)
                                    for x,(lo,hi) in zip(forms,b,strict=True)):
                    continue
                check(distance(v,z)<=r2 and ip(v,v)<=ip(u,u),"uncovered vertex")
                pts.add(v)
    check(u in pts and len(pts)==out["vertices"],"vertex list")
    check(type(out["weights"]) is list and type(out["support"]) is list and
          1<=len(out["support"])==len(out["weights"])<=m+1,"support")
    points = list(map(vector,out["support"]))
    w = list(map(rat,out["weights"]))
    check(min(w)>=0 and sum(w)==1,"convex weights")
    check(all(v in pts and distance(v,z)==r2 for v in points),"contact")
    check(tuple(ip(w,col) for col in zip(*points,strict=True))==z,"contact mean")
    return r2


if __name__=="__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("source",type=Path)
    p.add_argument("result",type=Path)
    a = p.parse_args()
    r = verify(json.loads(a.source.read_text()),json.loads(a.result.read_text()))
    print("Verified every signed cell. Squared radius",r)
