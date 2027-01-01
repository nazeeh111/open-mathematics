"""Audit a middle-rank certificate using all minors and sets of labels."""
from itertools import combinations
from fractions import Fraction
import argparse
from pathlib import Path
import json
from audit import check,rational,table


def verify(data,r):
    check(type(data) is dict and type(data.get("rows")) is list and data["rows"]
          and type(data["rows"][0]) is list,"rows")
    a = data["rows"]
    n,m = len(a),len(a[0])
    check(m>=2 and n in (2*m-1,2*m) and all(type(t) is list and len(t)==m and
          all(type(x) is int for x in t) for t in a),"input dimensions")
    check(type(r) is dict and set(r)=={"format","anchor","maximum","edge","spread","squared_gains"}
          and r["format"]=="middle-swap-v1","format")
    labels = frozenset(range(n))
    h = r["anchor"]
    check(h is None or type(h) is int and h in labels,"anchor")
    W,T = rational(r["maximum"]),rational(r["spread"])
    g = r["squared_gains"]
    if h is not None:
        check(type(g) is list and len(g)==n,"gains")
        g = list(map(rational,g))
        check(g[h]==1,"reference")
    else:
        check(g is None,"unexpected gains")
    check(type(r["edge"]) is list and len(r["edge"])==4,"edge")
    i,j,x,y = r["edge"]
    check(type(i) is int and type(j) is int and i!=j and {i,j}<=labels and
          (h is None or h==i),"exchange labels")
    for t in (x,y):
        check(type(t) is list and len(t)==m-1 and all(type(k) is int and
              k in labels-{i,j} for k in t) and t==sorted(set(t)),"context")
    d = table(a)
    k = m-1
    def central(s,t):
        size = 2*len(s-t)
        return size==2*(k//2) if n%2 else abs(size-k)<=1 and size>0

    def quot(i,j,s):
        return Fraction(d[s|{j}],d[s|{i}])

    x,y = frozenset(x),frozenset(y)
    check(central(x,y) and quot(i,j,x)==W*quot(i,j,y),"witness")
    exact = Fraction(1)
    for i,j in combinations(range(n),2):
        idx = labels-{i,j}
        values = {frozenset(t):quot(i,j,frozenset(t)) for t in combinations(idx,k)}
        low,high = min(values.values()),max(values.values())
        if g is not None:
            check(high**2*g[j]<=T**2*g[i] and g[i]<=T**2*low**2*g[j],"gain bound")
            if h not in (i,j):
                continue
            check(high*low*g[j]==g[i],"centering")
        exact = max(exact,high/low)
        # An incompatible pair would have both endpoints beyond
        # these necessary thresholds. Check every such pair.
        if high>W*low:
            upper = [(s,v) for s,v in values.items() if v>W*low]
            lower = [(s,u) for s,u in values.items() if u*W<high]
            for s,v in upper:
                for t,u in lower:
                    if central(s,t):
                        check(v<=u*W,"stronger central exchange")
    check(exact==T and W<=T<=W**2,"spread")
    return W,T


if __name__=="__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("source",type=Path)
    p.add_argument("record",type=Path)
    args = p.parse_args()
    verify(json.loads(args.source.read_text()),json.loads(args.record.read_text()))
    print("Verified the middle swap and the spread.")
