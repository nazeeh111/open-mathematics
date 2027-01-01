"""Build or verify exact signal pairs for a chosen critical-count design.

By default all sensor rows are normalized to unit length. Optionally supply
a nonsingular integer right map and positive integer squared gains. One common
factor then brings the largest row length to one. Signal errors ignore sign.
"""
import argparse
from fractions import Fraction as F
from math import gcd,isqrt
from pathlib import Path
import json

from certificate import verify,upper,split,rows_of,determinant,need,weights
from compact import save,det,common


def norm2(x):
    return sum(v*v for v in x)


def dot(x,y):
    return sum(u*v for u,v in zip(x,y,strict=True))


def design(data,settings):
    a = rows_of(data)
    n,m = len(a),len(a[0])
    need(n==2*m-1,"requires 2m-1 sensors")
    need(type(settings) is dict and set(settings)<={"map","squared_gains"},"gain settings")
    u = settings.get("map",[[int(i==j) for j in range(m)] for i in range(m)])
    need(type(u) is list and len(u)==m and all(
        type(row) is list and len(row)==m and all(type(y) is int for y in row)
        for row in u) and determinant(u)!=0,"invertible right map")
    x = [[dot(r,c) for c in zip(*u,strict=True)] for r in a]
    if "squared_gains" in settings:
        w = list(weights(settings["squared_gains"],n))
    else:
        w = common([F(1,norm2(r)) for r in x])
    d = max(t*norm2(r) for t,r in zip(w,x,strict=True))
    return x,w,d


def normal(rows):
    m = len(rows)+1
    z = [(-1)**j*det([r[:j]+r[j+1:] for r in rows]) for j in range(m)]
    g = gcd(*z)
    need(g and all(dot(r,z)==0 for r in rows),"normal")
    return [u//g for u in z]


def check(data,settings,witness):
    """Read the measurements directly, without a volume or exchange record."""
    a,w,d = design(data,settings)
    m = len(a[0])
    need(type(witness) is dict and set(witness)=={"format","x","y"} and
         witness["format"]=="critical-signals-v1","signal record")
    x,y = witness["x"],witness["y"]
    need(all(type(z) is list and len(z)==m and all(type(v) is int for v in z)
             for z in (x,y)),"signals")
    dist = min(sum((u+sign*v)**2 for u,v in zip(x,y,strict=True)) for sign in [-1,1])
    need(dist>0,"same signal up to sign")
    diff = [t*(abs(dot(r,x))-abs(dot(r,y)))**2 for t,r in zip(w,a,strict=True)]
    return F(sum(diff),d*dist),[i for i,t in enumerate(diff) if t]


def construct(data,settings,rec):
    v = verify(data,rec)
    a,w,d = design(data,settings)
    _,b,c,i,j = split(rec,len(a),len(a[0]))
    r,s,t,u = v["volumes"]
    if r*s>t*u:
        b,c = sorted(set(b)-{i}|{j}),sorted(set(c)-{j}|{i})
        i,j = j,i
    # Use the better normal. The two row-gain ratios cancel in the product.
    def test(pair):
        basis,k = pair
        a0 = normal([a[h] for h in basis if h!=k])
        return F(w[k]*dot(a[k],a0)**2,d*norm2(a0)),basis,a0
    bound,basis,z = min(map(test,[(b,i),(c,j)]))
    need(bound<=v["omega2"],"exchange guarantee")
    h = normal([r for k,r in enumerate(a) if k not in basis])
    scale = isqrt(norm2(z)//norm2(h))+1
    out = {"format":"critical-signals-v1",
           "x":[scale*l+k for k,l in zip(z,h,strict=True)],
           "y":[scale*l-k for k,l in zip(z,h,strict=True)]}
    value,changed = check(data,settings,out)
    need(value<=bound and len(changed)<=1,"signal check")
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("source",type=Path)
    ap.add_argument("record",type=Path,help="pair certificate or, with --check, signal pair")
    ap.add_argument("--settings",type=Path)
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument("--write",type=Path,help="save two integer signals")
    mode.add_argument("--check",action="store_true",help="check the signals using only the array and settings")
    opt = ap.parse_args()
    a = json.loads(opt.source.read_text())
    s = json.loads(opt.settings.read_text()) if opt.settings else {}
    data = json.loads(opt.record.read_text())
    pair = data if opt.check else construct(a,s,data)
    val,ids = check(a,s,pair)
    if opt.write:
        save(pair,opt.write)
    print("Changed sensor labels (zero-based)",ids)
    print("Amplitude difference / signal distance up to sign <=",upper(val,2,13))


if __name__=="__main__":
    main()
