"""Construct the paper's full-spark complementary arrays over the rationals.

Set t = b^(-k). Use 0 <= step <= k-2 to move between the two endpoints
of the exponent comparison. The JSON rows span the required plane.
Use their orthonormal column representative for the performance comparison.
"""
from fractions import Fraction as F
from itertools import combinations
from math import comb, gcd, prod
import argparse
import json
from pathlib import Path

from check import det, need


def construction(k, b, step):
    need(type(k) is int and k>=2 and type(b) is int and b>=2,"k,b integers >=2")
    need(type(step) is int and 0<=step<=k-2,"step in 0..k-2")
    u = b**k
    # Y multiplied by a common factor u, with positive nodes first.
    y = [[u]+[i**j for j in range(1,k)] for i in range(1,k+2)]
    y += [[1]+[u*(-i)**j for j in range(1,k)] for i in range(1,k+1)]
    # Clear only a common denominator in the orthogonal complement.
    a = y[:k+1]
    c = [list(row) for row in zip(*y[k+1:])]
    d = det(c)
    need(d != 0,"negative Vandermonde")
    x = [[int(i==j)*d for j in range(k+1)] for i in range(k+1)]
    for i in range(k):
        x.append([det([r[:i]+[-v]+r[i+1:] for r,v in zip(c,q,strict=True)])
                  for q in a])
    # Multiplying the positive nodes of Y by b^step is equivalent
    # to multiplying the negative nodes of X by b^step up to scale.
    for i in range(k+1,2*k+1):
        x[i] = [v*b**step for v in x[i]]
    for i in range(k+1):
        y[i] = [v*b**step for v in y[i]]
    for s in zip(*x):
        for t in zip(*y):
            need(sum(v*w for v,w in zip(s,t,strict=True))==0,"complement")
    for j in range(k+1):
        common = gcd(*(row[j] for row in x))
        for row in x:
            row[j] //= common
    return x,y


def verify(k,b,step):
    x,y = construction(k,b,step)
    nodes = list(range(1,k+2))+list(range(-1,-k-1,-1))
    factor = None
    ratio = F(1)
    values = {}
    for ix in combinations(range(len(y)),k):
        jx = sorted(set(range(len(y)))-set(ix))
        small = abs(det([y[i] for i in ix]))
        big = abs(det([x[i] for i in jx]))
        need(small and big,"rank")
        if factor is None:
            factor = F(big,small)
        need(big==factor*small,"complementary minors")
        a = sum(i<=k for i in ix)
        vand = prod(abs(nodes[i]-nodes[j]) for i,j in combinations(ix,2))
        lead = b**(k*(k-abs(a-1))+a*step)
        need(lead<=small<=vand*lead,"interpolation")
        values[ix] = small
    for ix,xv in values.items():
        for j in range(len(y)):
            if j not in ix:
                for i in ix:
                    other = tuple(sorted(set(ix)-{i}|{j}))
                    ratio = max(ratio,F(xv,values[other]))
    return len(values),F(max(values.values()),min(values.values())),ratio


def constants():
    # At k=3 and t=10^-36 the lower bound on the gain from step=0
    # relative to every volume optimizer exceeds 190000.
    k,n,c = 3,7,84
    x = [1,2,3,4,-1,-2,-3]
    need(max(prod(abs(i-j) for i,j in combinations(s,2))
             for s in combinations(x,k))==c,"Vandermonde bound")
    need(10**48>190000**4*c**12*comb(n,k)*13**2,"volume comparison")
    need(10**72>(3*10**28)**2*c**6*5*comb(n,k)*13,"isotropic comparison")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("k",type=int)
    ap.add_argument("b",type=int)
    ap.add_argument("step",type=int)
    ap.add_argument("--write",type=Path,help="new JSON array for other programs")
    ap.add_argument("--check",action="store_true",help="enumerate all bases")
    opt = ap.parse_args()
    args = opt.k,opt.b,opt.step
    a,_ = construction(*args)
    if opt.write is not None:
        # Use exclusive creation for the caller's path.
        with opt.write.open("x") as f:
            json.dump({"rows":a},f)
            f.write("\n")
    if opt.check or opt.write is None:
        constants()
        total,gap,exchange = verify(*args)
        print(total,"complementary pairs, D =",gap,"K =",exchange)


if __name__=="__main__":
    main()
