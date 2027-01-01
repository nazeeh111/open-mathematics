"""Verify two blocks and a one-row exchange under every positive scaling.

Uses only integer arithmetic, fractions and the input rows. The relative
volume is divided by RMS across all maximal minors at the unknown gains.
The stability bound is for omega divided by the largest row norm. It uses
the swap, independently of the trial weights or the volume comparison.
"""
import argparse
from fractions import Fraction as F
from functools import lru_cache
from math import prod,comb,isqrt
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"dispersion"))
from verify import need, determinant, rows_of, block, weights


def layout(n,m,shared):
    need(n in (2*m-1,2*m),"need 2m-1 or 2m rows")
    if n==2*m:
        need(shared is None,"requires disjoint blocks")
    else:
        need(type(shared) is int and 0<=shared<n,"prescribed common row")
    return [i for i in range(n) if i!=shared]


def split(record,n,m):
    a = record["shared"]
    labels = layout(n,m,a)
    b = block(record["first"],n,m)
    need(a is None or a in b,"shared row absent")
    c = tuple(i for i in range(n) if i not in b or i==a)
    pair = record["exchange"]
    need(type(pair) is list and len(pair)==2 and all(type(i) is int for i in pair),"exchange")
    i,j = pair
    need(i in b and i not in c and j in c and j not in b,"invalid exchange")
    return labels,b,c,i,j


def four_volumes(rows,b,c,i,j):
    def vol(basis):
        return abs(determinant([rows[t] for t in basis]))
    v = [vol(b),vol(c),vol(sorted(set(b)-{i}|{j})),vol(sorted(set(c)-{j}|{i}))]
    need(min(v)>0,"singular witness block")
    return v


@lru_cache(maxsize=4)
def probabilities(rows,w,shared,labels):
    """Condition on the common label by a bordered Gram determinant.

    The border extracts the coefficient of its squared gain. The shared
    gain itself is omitted. Deletion gives each remaining inclusion.
    """
    m = len(rows[0])
    g = [[sum(w[k]*rows[k][i]*rows[k][j] for k in labels)
          for j in range(m)] for i in range(m)]

    def mass(a):
        if shared is None:
            return determinant(a)
        u = list(rows[shared])
        return -determinant([r+[t] for r,t in zip(a,u,strict=True)]+[u+[0]])

    z = mass(g)
    need(z>0,"conditional rank")
    counts = []
    for k in labels:
        x = rows[k]
        z0 = mass([[g[i][j]-w[k]*x[i]*x[j] for j in range(m)] for i in range(m)])
        need(0<=z0<=z,"deletion")
        counts.append(z-z0)
    need(2*sum(counts)==len(labels)*z,"sum of inclusion masses")
    return z,tuple(counts)


def verify(data,record):
    rows = rows_of(data)
    n,m = len(rows),len(rows[0])
    need(type(record) is dict and set(record)=={"format","first","shared","exchange","weights"}
         and record["format"]=="critical-pair-v1","pair record")
    ids,b,c,i,j = split(record,n,m)
    a = record["shared"]
    w = weights(record["weights"],n)
    need(a is None or w[a]==1,"common weight convention")
    d,e,h,k = four_volumes(rows,b,c,i,j)
    z,v = probabilities(tuple(map(tuple,rows)),w,a,tuple(ids))
    # Work in log2 coordinates relative to these trial weights. Compress
    # gaps by using the integer total mass instead of a crude height bound.
    bits = 48
    box = (len(ids)-1)*(bits+(z-1).bit_length())
    loss = F(box*sum(max(z-2*t,0) for t in v),2*z)
    need(loss<1,"residual too large, refine the trial weights")
    factor = (1+F(1,2**bits))/(1-loss)
    # Upper bound on the fourth power of the smaller relative volume.
    fourth = F((comb(n,m)*d*e)**2 * prod(w[t] for t in ids),z*z)*factor**2
    # At least one ratio across these two opposite exchanges is at
    # least sqrt(imbalance), including the reverse direction if needed.
    imbalance = F(max(h*k,d*e),min(h*k,d*e))
    return dict(first=b,second=c,volumes=(d,e,h,k),loss=loss,volume4=fourth,
                omega2=1/imbalance,trial4=fourth/factor**2)


def upper(x,p,digits=10):
    need(p in (2,4) and x>=0 and type(digits) is int and 1<=digits<=40,"root")
    scale = 10**digits
    a,b = x.numerator*scale**p,x.denominator
    u = isqrt(a//b)
    if p==4:
        u = isqrt(u)
    u += int(u**p*b<a)
    need(u**p*b>=a and (u==0 or (u-1)**p*b<a),"ceil")
    return str(u//scale)+"."+str(u%scale).zfill(digits)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("source",type=Path)
    ap.add_argument("record",type=Path)
    ap.add_argument("--volume-below",type=F,help="require a strict upper bound")
    ap.add_argument("--omega-below",type=F,help="require a strict stability bound")
    opt = ap.parse_args()
    r = verify(json.loads(opt.source.read_text()),json.loads(opt.record.read_text()))
    print("Zero-based blocks",list(r["first"]),list(r["second"]))
    print("For all positive gains and invertible column changes")
    print("Smaller volume / RMS <=",upper(r["volume4"],4))
    print("Omega / largest row length <=",upper(r["omega2"],2))
    if opt.volume_below is not None:
        need(opt.volume_below>0 and r["volume4"]<opt.volume_below**4,"volume target")
    if opt.omega_below is not None:
        need(opt.omega_below>0 and r["omega2"]<opt.omega_below**2,"stability target")


if __name__=="__main__":
    main()
