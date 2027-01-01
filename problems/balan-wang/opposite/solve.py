"""Minimize the largest one-row determinant ratio over positive row gains.

All arithmetic is exact. Write kappa**d = q and gain[i]**d = w[i].
A cycle proves the lower bound, and w proves the matching upper bound.
The maximum opposite swap uses only coverings by two blocks.
"""
import argparse
from fractions import Fraction as F
from itertools import combinations
from math import isqrt
from pathlib import Path
import json
import os
from tempfile import NamedTemporaryFile


def need(value,why):
    if not value:
        raise ValueError(why)


def rows(data):
    need(type(data) is dict and "rows" in data,"input needs rows")
    a = data["rows"]
    need(type(a) is list and a and type(a[0]) is list,"integer rows")
    n,m = len(a),len(a[0])
    need(m>=2 and n in (2*m-1,2*m),"expected 2m-1 or 2m rows in dimension m>=2")
    need(all(type(r) is list and len(r)==m and all(type(x) is int for x in r)
             for r in a),"integer rows")
    return a


def save(path,data):
    """Atomic write without overwriting a different output."""
    body = (json.dumps(data,indent=2)+"\n").encode()
    path.parent.mkdir(exist_ok=True,parents=True)
    if path.exists():
        need(body==path.read_bytes(),"different output at "+str(path))
        return
    with NamedTemporaryFile("wb",dir=path.parent,delete=False) as f:
        f.write(body)
    name = Path(f.name)
    try:
        try:
            os.link(name,path)
        except FileExistsError:
            need(path.read_bytes()==body,"different output at "+str(path))
    finally:
        name.unlink()


def det(a):
    work = [row[:] for row in a]
    sign = den = 1
    for i in range(len(a)-1):
        if not work[i][i]:
            j = next((j for j in range(i+1,len(a)) if work[j][i]),None)
            if j is None:
                return 0
            work[i],work[j] = work[j],work[i]
            sign = -sign
        pivot = work[i]
        for t in work[i+1:]:
            for j in range(i+1,len(a)):
                t[j],r = divmod(pivot[i]*t[j]-t[i]*pivot[j],den)
                need(r==0,"fraction-free determinant")
        den = pivot[i]
    return sign*work[-1][-1]


def members(mask,n):
    return [i for i in range(n) if mask>>i&1]


def volumes(a):
    n,m = len(a),len(a[0])
    tab = {}
    for b in combinations(range(n),m):
        x = abs(det([a[i] for i in b]))
        need(x>0,"singular block "+str(b))
        tab[sum(1<<i for i in b)] = x
    return tab


def graph(a):
    n = len(a)
    all_rows = (1<<n)-1
    tab = volumes(a)
    arcs = {}
    best = None
    num,den = 0,1
    for b,x in tab.items():
        outside = all_rows^b
        take = members(outside,n)
        inside = members(b,n)
        for i in inside:
            splits = [outside] if n%2==0 else [outside|(1<<k) for k in inside if k!=i]
            for j in take:
                switch = (1<<i)|(1<<j)
                y = tab[b^switch]
                old = arcs.get((i,j))
                if old is None or y*old[1]>x*old[0]:
                    arcs[i,j] = (y,x,b)
                # The other orientation of a covering pair is redundant.
                # Keep both directions along each exchange.
                for c in splits:
                    if b>c:
                        continue
                    u,v = y*tab[c^switch],x*tab[c]
                    if u*den>num*v:
                        best = (b,c,i,j)
                        num,den = u,v
    need(len(arcs)==n*(n-1) and best is not None,"complete directed graph")
    return {e:(F(u,v),b) for e,(u,v,b) in arcs.items()},best,F(num,den)


def optimum(n,arcs):
    """Largest cycle geometric mean by closed walks of length at most n."""
    power,length = F(0),1
    cycle = None
    for start in range(n):
        layer = {start:(F(1),[start])}
        for k in range(1,n+1):
            new = {}
            for i,(p,path) in layer.items():
                for j in range(n):
                    if i==j:
                        continue
                    value = p*arcs[i,j][0]
                    if j not in new or new[j][0]<value:
                        new[j] = value,path+[j]
            layer = new
            if start in new:
                p,path = new[start]
                if p**length>power**k or (p**length==power**k and k<length):
                    power,length,cycle = p,k,path
    need(cycle and len(set(cycle))==length,"shortest optimal closed walk")
    # The normalized gains are maximum weights of paths starting at i.
    cost = {(i,j):v**length/power for (i,j),(v,_) in arcs.items()}
    w = [F(1)]*n
    for _ in range(n-1):
        w = [max([F(1)]+[cost[i,j]*w[j] for j in range(n) if j!=i]) for i in range(n)]
    need(all(w[i]>=v*w[j] for (i,j),v in cost.items()),"path upper bound")
    return cycle,power,w


def ratio(u):
    return [u.numerator,u.denominator]


def solve(data):
    a = rows(data)
    n = len(a)
    arcs,(b,c,i,j),v = graph(a)
    walk,q,w = optimum(n,arcs)
    cycle = [[i,j,members(arcs[i,j][1],n)] for i,j in zip(walk,walk[1:])]
    return {"format":"opposite-v1","cycle":cycle,"power":ratio(q),"gains":[ratio(z) for z in w],
            "opposite":[members(b,n),members(c,n),i,j],"value":ratio(v)}


def root(q,d,digits=9):
    """Integer endpoints in units of 10**-digits."""
    scale = 10**digits
    u,v = q.numerator*scale**d,q.denominator
    if d==2:
        lo = isqrt(u//v)
    else:
        lo,hi = 0,1<<((max(0,(u//v).bit_length())+d-1)//d)
        while hi-lo>1:
            mid = (hi+lo)//2
            if mid**d*v<=u:
                lo = mid
            else:
                hi = mid
    def text(k):
        return f"{k//scale}.{k%scale:0{digits}d}"
    return text(lo),text(lo+(lo**d*v!=u))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source",type=Path)
    parser.add_argument("destination",type=Path)
    a = parser.parse_args()
    result = solve(json.loads(a.source.read_text()))
    save(a.destination,result)
    print("Best maximum ratio",*root(F(*result["power"]),len(result["cycle"])))
    print("Opposite lower bound",*root(F(*result["value"]),2))
    print("Cycle length",len(result["cycle"]))


if __name__=="__main__":
    main()
