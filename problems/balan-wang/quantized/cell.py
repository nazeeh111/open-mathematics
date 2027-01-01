"""Compute the worst separation with a single unequal raw reading.

Use integer rows. Every row is divided by its Euclidean length. A b-bit
amplitude grid has L=2**b-1 equal intervals on [0,1]. Code ties round up.
This search is exhaustive and exponential in the dimension.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations
from math import isqrt,gcd
from pathlib import Path
from tempfile import NamedTemporaryFile
import os
import argparse
import json


def need(condition,message):
    if not condition:
        raise ValueError(message)


def read(path):
    return json.loads(path.read_text())


def save(result,path):
    """Install a complete result. Preserve previous results on conflict."""
    data = (json.dumps(result,indent=2)+"\n").encode()
    path.parent.mkdir(parents=True,exist_ok=True)
    if path.exists():
        need(path.read_bytes()==data,"different result at "+str(path))
        return
    with NamedTemporaryFile("wb",dir=path.parent,delete=False) as out:
        out.write(data)
    tmp = Path(out.name)
    try:
        try:
            os.link(tmp,path)
        except FileExistsError:
            need(path.read_bytes()==data,"different result at "+str(path))
    finally:
        tmp.unlink(missing_ok=True)


def directions(data):
    need(type(data) is dict and type(data.get("rows")) is list and data["rows"],"rows")
    rows = data["rows"]
    need(type(rows[0]) is list,"rows")
    m = len(rows[0])
    need(m>=2 and len(rows)==2*m-1,"critical row count")
    need(all(type(r) is list and len(r)==m and all(type(x) is int for x in r)
             and any(r) for r in rows),"nonzero integer rows")
    return rows


def dot(x,y):
    return sum(u*v for u,v in zip(x,y,strict=True))


def norm(x):
    return dot(x,x)


def normal(matrix):
    """All cofactors in one elimination, using a free column at the end."""
    t = [r[:] for r in matrix]
    k = len(t)
    perm = list(range(k+1))
    den = 1
    for i in range(k):
        if t[i][i]==0:
            j = next((j for j in range(i+1,k+1) if t[i][j]),None)
            need(j is not None,"dependent normals")
            perm[i],perm[j] = perm[j],perm[i]
            for row in t:
                row[i],row[j] = row[j],row[i]
        p = t[i][i]
        for row in t[i+1:]:
            for j in range(i+1,k+1):
                row[j],r = divmod(p*row[j]-row[i]*t[i][j],den)
                need(r==0,"inexact elimination")
        den = p
    u = [0]*k+[den]
    for i in reversed(range(k)):
        u[i],r = divmod(-sum(t[i][j]*u[j] for j in range(i+1,k+1)),t[i][i])
        need(r==0,"inexact substitution")
    common = gcd(*u)
    v = [0]*(k+1)
    for j,z in zip(perm,u,strict=True):
        v[j] = z//common
    need(norm(v)>0 and all(dot(row,v)==0 for row in matrix),"bad normal")
    return v


def floor_root(x):
    return isqrt(x.numerator//x.denominator)


def ceil_root(x):
    k = floor_root(x)
    return k+(k*k<x)


def code_sum(a,b):
    """Round sqrt(a)+sqrt(b) to the nearest integer with upper ties."""
    # Round 2*(sqrt(a)+sqrt(b)) toward zero first.
    a,b = 4*a,4*b
    n = floor_root(a)+floor_root(b)
    g = (n+1)**2-a-b
    if g<=0 or g*g<=4*a*b:
        n += 1
    return (n+1)//2


@dataclass(frozen=True)
class Split:
    """p^2=x >= y=q^2, rho^2=z and rho*p*q=w. All fields are rational."""
    i: int
    v: tuple
    x: F
    y: F
    z: F
    w: F

    def level(self):
        j = ceil_root(self.x/(4*self.y))
        s = F(j*j,self.x)+1/(4*self.y)+self.w*j/(self.x*self.y)
        return ceil_root(s)

    def possible(self,L,t):
        """Return the smallest feasible code for separation >= 2t or None."""
        d = t*t
        if 4*L*L*self.y*d>=1:
            return None
        # N(t,t)<=1.
        h = 1-2*d
        if h<0 or h*h<4*d*d*self.z:
            return None
        j = code_sum(L*L*d*self.x,L*L*d*self.y)
        if j==0:
            return 0
        # Multiply the last norm condition by p². The irrational term
        # is 2 e t sqrt(y) * (1+w/y) with w=rho*p*q.
        e = F(2*j-1,2*L)
        h = self.x-d*(self.x+self.y+2*self.w)-e*e
        if h<0 or h*h*self.y<4*e*e*d*(self.y+self.w)**2:
            return None
        return j


def split(rows,ns,i,v,u):
    V,U = ns[v],ns[u]
    r = rows[i]
    a,b = abs(dot(r,V)),abs(dot(r,U))
    need(a*b!=0,"singular block")
    s,x,y,c = norm(r),norm(V),norm(U),abs(dot(V,U))
    p,q = F(a*a,s*x),F(b*b,s*y)
    if p<q:
        p,q = q,p
        v = u
    return Split(i,v,p,q,F(c*c,x*y),F(a*b*c,s*x*y))


def normal_table(rows):
    return {s:normal([rows[i] for i in s])
            for s in combinations(range(len(rows)),len(rows[0])-1)}


def splits(rows,ns):
    for i in range(len(rows)):
        labels = [j for j in range(len(rows)) if j!=i]
        for tail in combinations(labels[1:],len(rows[0])-2):
            v = (labels[0],)+tail
            u = tuple(j for j in labels if j not in v)
            yield split(rows,ns,i,v,u)


def scan(options,L,digits):
    """Find grid endpoints for the *distance*, allowing an open supremum."""
    need(type(L) is int and L>=1,"positive integer interval count")
    need(type(digits) is int and 1<=digits<=100,"precision in 1..100")
    s = 10**digits
    # Checking a current lower endpoint plus one unit can prune a
    # split. The single-row bound is especially useful at high L.
    best,who,code = -1,None,None
    for obj in options:
        lo = best+1
        hi = min(2*s,ceil_root(F(s*s,L*L*obj.y)))
        if lo>=hi:
            continue
        value = obj.possible(L,F(lo,2*s))
        if value is None:
            continue
        while hi>lo+1:
            mid = (hi+lo)//2
            c = obj.possible(L,F(mid,2*s))
            if c is not None:
                lo,value = mid,c
            else:
                hi = mid
        best,who,code = lo,obj,value
    need(who is not None,"missing lower witness")
    return {"L":L,"digits":digits,"lower":best,"upper":best+1,
            "i":who.i,"v":list(who.v),"code":code}


def solve(data,levels,digits=9):
    rows = directions(data)
    ns = normal_table(rows)
    options = list(splits(rows,ns))
    h2 = min(o.y for o in options)
    critical = min((o.level(),o.i,o.v) for o in options if o.y==h2)
    need(type(levels) is list and levels and all(type(n) is int and n>0 for n in levels)
         and len(levels)==len(set(levels)),"distinct positive L values")
    return {"format":"one-sensor-grid-v1","h2":[h2.numerator,h2.denominator],
            "threshold":critical[0],"i":critical[1],"v":list(critical[2]),
            "distances":[scan(options,L,digits) for L in levels]}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("input",type=Path)
    ap.add_argument("output",type=Path)
    ap.add_argument("--intervals",type=int,nargs="+",default=[15,255,4095])
    ap.add_argument("--digits",type=int,default=9)
    args = ap.parse_args()
    r = solve(read(args.input),args.intervals,args.digits)
    save(r,args.output)
    print("Exact h squared",*r["h2"],"as numerator and denominator")
    print("First interval count with sharp one-row limit",r["threshold"])
    for d in r["distances"]:
        print("L",d["L"],"distance in",d["lower"],d["upper"],"times 10^-"+str(d["digits"]))


if __name__=="__main__":
    main()
