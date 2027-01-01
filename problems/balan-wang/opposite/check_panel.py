"""Audit the bounds with direct expansion of all minors and all single swaps.

The certificate claims a lower witness and an upper bound from explicit
gains. These are valid without trusting the selection or count of tests.
"""
import argparse
from fractions import Fraction
from math import isqrt
import json
from pathlib import Path
from audit import rational, table, check


def verify(data,r,exponent=20):
    check(type(data) is dict and type(data.get("rows")) is list and data["rows"],"rows")
    x = data["rows"]
    check(type(x[0]) is list,"first row")
    n,m = len(x),len(x[0])
    check(n==2*m-1 and m>=3 and all(type(v) is list and len(v)==m and
          all(type(z) is int for z in v) for v in x),"integer array")
    names = {"format","anchor","test","ratio","squared_gains","upper"}
    check(type(r) is dict and set(r)==names and r["format"]=="opposite-bounds-v1","record")
    a = r["anchor"]
    check(type(a) is int and 0<=a<n,"anchor")
    check(type(r["test"]) is list and len(r["test"])==3,"test")
    j,s,t = r["test"]
    check(type(j) is int and 0<=j<n and a!=j,"other label")
    for u in (s,t):
        check(type(u) is list and len(u)==m-1 and all(type(i) is int and 0<=i<n and
              i not in (a,j) for i in u) and sorted(set(u))==u,"context")
    s,t = frozenset(s),frozenset(t)
    check(len(s-t)==(m-1)//2,"distance")
    check(type(r["squared_gains"]) is list and len(r["squared_gains"])==n,"gains")
    w = list(map(rational,r["squared_gains"]))
    f,h = rational(r["ratio"]),rational(r["upper"])
    check(exponent in (12,20) and w[a]==1 and 1<=f<=h**2 and h<=f**exponent,"bound order")
    p = table(x)
    check(p[s|{j}]*p[t|{a}]==f*p[s|{a}]*p[t|{j}],"lower witness")
    # Compress the scan by direction. For fixed i and j the gain
    # factor is constant. All comparisons in the loop use integers.
    labels = set(range(n))
    best = {}
    for b,v in p.items():
        for i in b:
            for q in labels-b:
                u = p[(b-{i})|{q}]
                c,d = best.get((i,q),(0,1))
                if u*d>v*c:
                    best[i,q] = u,v
    check(len(best)==n*(n-1),"all directions")
    squared = max(Fraction(u,v)**2*w[q]/w[i] for (i,q),(u,v) in best.items())
    check(f<=squared<=h**2,"upper gain bound")
    return f,h,squared


def bracket(x):
    t = isqrt(x.numerator*10**18//x.denominator)
    def dec(k):
        return f"{k//10**9}.{k%10**9:09d}"
    return dec(t),dec(t+1)


if __name__=="__main__":
    a = argparse.ArgumentParser(description=__doc__)
    a.add_argument("source",type=Path)
    a.add_argument("record",type=Path)
    a.add_argument("--exponent",type=int,default=20,choices=[12,20])
    args = a.parse_args()
    data = json.loads(args.source.read_text())
    f,h,squared = verify(data,json.loads(args.record.read_text()),args.exponent)
    m = len(data["rows"][0])
    print("Verified the fixed-distance lower witness and every gain inequality.")
    print("Optimal imbalance at least",bracket(f)[0])
    print("Actual imbalance after the supplied gains at most",bracket(squared)[1])
    print("After these gains, whitening and normalization at maximum row length one,")
    print("the least singular value on every block is at least",
          bracket(1/(1+m*(m-1)*squared))[0])
