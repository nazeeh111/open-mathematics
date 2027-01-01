"""Check gains by every directed exchange and by one closed cycle.

No search, linear solver or numerical dependencies. Computes all determinants
by expansion along successive columns. All row labels start at zero.
"""
from fractions import Fraction
from itertools import combinations
from math import comb,prod
from pathlib import Path
import argparse
import json

HERE = Path(__file__).resolve().parent


def check(ok,reason):
    if not ok:
        raise ValueError(reason)


def rational(x):
    check(type(x) is list and len(x)==2 and all(type(t) is int and t>0 for t in x),
          "positive rational pair")
    return Fraction(*x)


def table(a):
    n,m = len(a),len(a[0])
    entries = {():1}
    for k in range(1,m+1):
        entries = {s:sum((-1 if (j+k)%2==0 else 1)*a[i][k-1]*entries[s[:j]+s[j+1:]]
                       for j,i in enumerate(s)) for s in combinations(range(n),k)}
    check(len(entries)==comb(n,m) and all(entries.values()),"full spark")
    return {frozenset(t):abs(u) for t,u in entries.items()}


def verify(data,r):
    check(type(data) is dict and type(data.get("rows")) is list and data["rows"],"rows")
    a = data["rows"]
    check(type(a[0]) is list,"dimension")
    n,m = len(a),len(a[0])
    check(m>=2 and n in [2*m,2*m-1] and all(type(row) is list and len(row)==m and
          all(type(z) is int for z in row) for row in a),"array")
    check(type(r) is dict and set(r)=={"format","cycle","power","gains","opposite","value"}
          and r["format"]=="opposite-v1","record")
    check(type(r["cycle"]) is list and 2<=len(r["cycle"])<=n,"cycle")
    power,value = rational(r["power"]),rational(r["value"])
    check(type(r["gains"]) is list and len(r["gains"])==n,"gain count")
    w = list(map(rational,r["gains"]))
    d = table(a)
    labels = frozenset(range(n))

    def block(b):
        check(type(b) is list and len(b)==m and all(type(t) is int for t in b)
              and b==sorted(b) and frozenset(b) in d,"block")
        return frozenset(b)

    def pair(i,j,b):
        check(type(i) is int and i in b and type(j) is int and j in labels-b,"edge")
        return b.difference([i]).union([j])

    seen = set()
    factors = []
    k = len(r["cycle"])
    for t,entry in enumerate(r["cycle"]):
        check(type(entry) is list and len(entry)==3,"edge length")
        i,j,src = entry
        b = block(src)
        u = pair(i,j,b)
        if t==0:
            start = i
        else:
            check(i==end,"broken cycle")
        check(i not in seen,"repeated vertex")
        end = j
        seen.add(i)
        factors.append(Fraction(d[u],d[b]))
    check(end==start and prod(factors)==power,"cycle value")

    ex = r["opposite"]
    check(type(ex) is list and len(ex)==4,"opposite")
    b,c = map(block,ex[:2])
    i,j = ex[2:]
    check(b|c==labels,"missing label")
    check(Fraction(d[pair(i,j,b)]*d[pair(j,i,c)],d[b]*d[c])==value,"witness value")
    # The maximum outgoing ratio on each directed pair suffices to
    # check feasibility for every block. Check the covering products
    # separately, looping over both orientations and every shared label.
    count = 0
    for i in labels:
        for j in labels-{i}:
            free = labels-{i,j}
            off = {}
            for s in combinations(sorted(free),m-1):
                t = frozenset(s)
                off[t] = d[t|{j}],d[t|{i}]
            g,h = 0,1
            for t,(x,y) in off.items():
                if x*h>g*y:
                    g,h = x,y
                other = free-t
                swaps = [other] if n==2*m else (other|{u} for u in t)
                for u in swaps:
                    e,f = off[u]
                    check(x*f*value.denominator<=y*e*value.numerator,"larger opposite swap")
                    count += 1
            check(g**k*w[j] <= h**k*power*w[i],"infeasible gains")
    check(count==n*(n-1)*comb(n-2,m-1)*(m-1 if n%2 else 1),"count")
    check(value**k<=power**2,"comparison")
    return power,k,value,count


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("source",type=Path,nargs="?")
    p.add_argument("record",type=Path,nargs="?")
    args = p.parse_args()
    check((args.source is None)==(args.record is None),"pass both paths or neither")
    cases = [(args.source,args.record)] if args.source else [
        (f,HERE/"records"/f.name) for f in sorted((HERE.parent/"orbits/unit").glob("*.json"))]
    if not args.source:
        check(len(cases)==13,"missing input")
    for src,rec in cases:
        q,k,v,count = verify(json.loads(src.read_text()),json.loads(rec.read_text()))
        print(src.name,"cycle length",k,"opposite tests",count,
              "equality" if v**k==q**2 else "strict",flush=True)


if __name__=="__main__":
    main()
