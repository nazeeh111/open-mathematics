"""Independent certificate reader for the quantization experiment.

Expands minors by exterior products. Uses the original two readings
in cell coordinates and the signed quadratic form of a block inverse.
This script uses no code from either search.
"""
from itertools import combinations,product
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import argparse
import json


def check(test,why):
    if not test:
        raise ValueError(why)


def require(record,keys):
    check(type(record) is dict and set(record)==set(keys.split()),"record shape")


def array(data):
    check(type(data) is dict and type(data.get("rows")) is list and data["rows"],"rows")
    a = data["rows"]
    check(type(a[0]) is list and len(a[0])>=2 and len(a)==2*len(a[0])-1,"dimensions")
    check(all(type(v) is list and len(v)==len(a[0]) and all(type(x) is int for x in v)
              for v in a),"integral array")
    return a


def dot(x,y):
    return sum(a*b for a,b in zip(x,y,strict=True))


def norms(a):
    """Exterior expansion over coordinate subsets, without elimination."""
    m = len(a[0])
    allrows = range(len(a))
    indices = tuple(range(m))
    parts = [[(c,[(c[:j]+c[j+1:],i,(-1)**j) for j,i in enumerate(c)])
              for c in combinations(indices,k)] for k in range(1,m)]
    v = {}
    for s in combinations(allrows,m-1):
        tab = {():1}
        for i,level in zip(s,parts,strict=True):
            tab = {c:sum(sign*a[i][j]*tab[u] for u,j,sign in work) for c,work in level}
        z = tuple((-1)**j*tab[indices[:j]+indices[j+1:]] for j in indices)
        check(all(dot(z,a[i])==0 for i in s),"annihilation")
        check(all(dot(z,a[i])!=0 for i in allrows if i not in s),"full spark required")
        v[s] = z
    return v


def chosen(labels,m,n):
    check(type(labels) is list and len(labels)==m and all(type(x) is int and 0<=x<n for x in labels)
          and labels==sorted(set(labels)),"integer labels")
    return tuple(labels)


def valid_index(x,n):
    check(type(x) is int and 0<=x<n,"valid label")


def up(q):
    x = isqrt(q.numerator//q.denominator)
    return x if x*x==q else x+1


def less(P,Q,t,L,k):
    """Is L*t*(1/sqrt(P)+1/sqrt(Q)) strictly below k+1/2?"""
    a = (L*t)**2
    w = (F(2*k+1,2)**2)*P*Q-a*(P+Q)
    return w>0 and w*w>4*a*a*P*Q


def candidate(P,Q,R,t,L):
    # P=1/p² and Q=1/q². In coordinates of the central row,
    # the norm is P*u² + Q*v² + 2*R*u*v, with R=rho/(p*q).
    if (2*L*t)**2>=Q:
        return None
    slack = 1-2*t*t
    if slack<0 or slack*slack*P*Q<4*t**4*R*R:
        return None
    lo,hi = -1,2*L+1
    while hi-lo>1:
        j = (lo+hi)//2
        if less(P,Q,t,L,j):
            hi = j
        else:
            lo = j
    if hi:
        k = F(2*hi-1,2*L)
        # Minimal center in the cell, for the smaller raw reading
        # on the lower boundary. The perturbation size is t/sqrt(Q).
        margin = Q-Q*P*k*k-(P+Q+2*R)*t*t
        if margin<0 or margin**2<4*Q*(P+R)**2*k*k*t*t:
            return None
    return hi


def one(a,ns,r):
    require(r,"format h2 threshold i v distances")
    check(r["format"]=="one-sensor-grid-v1","format")
    n,m = len(a),len(a[0])
    check(type(r["h2"]) is list and len(r["h2"])==2 and
          all(type(k) is int and k>0 for k in r["h2"]),"h squared")
    h = F(*r["h2"])
    check(type(r["threshold"]) is int and r["threshold"]>0,"threshold")
    valid_index(r["i"],n)
    target = (r["i"],chosen(r["v"],m-1,n))
    check(type(r["distances"]) is list and r["distances"],"record list")
    requests = {}
    for entry in r["distances"]:
        require(entry,"L digits lower upper i v code")
        valid_index(entry["i"],n)
        check(all(type(entry[key]) is int for key in ("L","digits","lower","upper","code")),
              "integer certificate")
        L,k = entry["L"],entry["digits"]
        check(L>=1 and L not in requests and 1<=k<=100 and 0<=entry["code"]<=L,"resolution")
        t = entry["lower"]
        check(0<=t<entry["upper"]==t+1,"unit interval")
        requests[L] = [F(t,2*10**k),F(t+1,2*10**k),
                       (entry["i"],chosen(entry["v"],m-1,n)),entry["code"],False]
    hit = False
    allrows = set(range(n))
    for v,V in ns.items():
        for i in allrows.difference(v):
            u = tuple(sorted(allrows.difference(v,{i})))
            U = ns[u]
            s = dot(a[i],a[i])
            x,y = abs(dot(a[i],V)),abs(dot(a[i],U))
            P,Q = F(s*dot(V,V),x*x),F(s*dot(U,U),y*y)
            if P>Q:
                continue
            R = F(s*abs(dot(U,V)),x*y)
            check(Q*h<=1,"smaller h")
            if Q*h==1:
                j = up(Q/(4*P))
                first = up(P*j*j+R*j+Q/4)
                check(first>=r["threshold"],"earlier sharp grid")
                hit |= target==(i,v) and first==r["threshold"]
            for L,req in requests.items():
                lo,hi,index,q,_ = req
                if index==(i,v):
                    check(candidate(P,Q,R,lo,L)==q,"infeasible lower witness")
                    req[4] = True
                if (2*L*hi)**2<Q:
                    check(candidate(P,Q,R,hi,L) is None,"attainable upper endpoint")
    check(hit and all(rec[4] for rec in requests.values()),"missing witness")


def box(a,ns,r):
    require(r,"format bits digits lower upper block sign")
    check(r["format"]=="box-limit-v1","format")
    check(all(type(r[key]) is int for key in ("bits","digits","lower","upper")),"integer fields")
    n,m = len(a),len(a[0])
    b = chosen(r["block"],m,n)
    check(type(r["sign"]) is list and len(r["sign"])==m and
          all(type(x) is int and x in (-1,1) for x in r["sign"]),"signs")
    k,l,h = r["digits"],r["lower"],r["upper"]
    check(1<=k<=100 and 0<=l<h<=l+2 and 1<=r["bits"]<=100000,"bounds")
    # All cofactor columns carry their actual sign and denominator.
    # Bound the signed cross terms directly by adjacent dyadic rationals.
    S = [dot(row,row) for row in a]
    for j in range(5):
        shift = 1 << ((r["bits"]+40)*(2**j))
        sq = {(i,k):S[i]*S[k]*shift*shift for i,k in combinations(range(n),2)}
        root = {k:isqrt(x) for k,x in sq.items()}
        confirmed = True
        lower = False
        for ids in combinations(range(n),m):
            raw = [ns[ids[:i]+ids[i+1:]] for i in range(m)]
            p = [dot(v,a[i]) for v,i in zip(raw,ids,strict=True)]
            d = abs(p[0])
            check(all(abs(t)==d for t in p),"cofactor signs")
            C = [v if t>0 else [-x for x in v] for t,v in zip(p,raw,strict=True)]
            diag = shift*sum(dot(v,v)*S[i] for v,i in zip(C,ids,strict=True))
            cross = []
            error = 0
            for u,v in combinations(range(m),2):
                pair = (ids[u],ids[v])
                coeff = 2*dot(C[u],C[v])
                cross.append((u,v,root[pair]*coeff))
                if root[pair]**2!=sq[pair]:
                    error += abs(coeff)
            denom = d*d*shift
            scale = 10**(2*r["digits"])
            def evaluate(sign):
                return diag+sum(c*sign[i]*sign[j] for i,j,c in cross)
            if ids==b:
                lower = (evaluate(r["sign"])-error)*scale>=l*l*denom
            if (max(evaluate(sig+(1,)) for sig in product([-1,1],repeat=m-1))+error)*scale>h*h*denom:
                confirmed = False
                break
        if lower and confirmed:
            return
    raise ValueError("could not prove both limit endpoints")


def both(data,record):
    require(record,"one box")
    a = array(data)
    ns = norms(a)
    one(a,ns,record["one"])
    box(a,ns,record["box"])


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("source",nargs="?",type=Path)
    p.add_argument("record",nargs="?",type=Path)
    opt = p.parse_args()
    check((opt.source is None)==(opt.record is None),"pass both paths or neither")
    if opt.source:
        a = array(json.loads(opt.source.read_text()))
        r = json.loads(opt.record.read_text())
        if "format" in r:
            (one if r["format"]=="one-sensor-grid-v1" else box)(a,norms(a),r)
        else:
            both({"rows":a},r)
        print("Verified",opt.record)
        return
    here = Path(__file__).resolve().parent
    files = sorted((here.parent/"orbits/unit").glob("*.json"))
    check(len(files)==13,"missing input")
    for f in files:
        both(json.loads(f.read_text()),json.loads((here/"records"/f.name).read_text()))
        print("Verified",f.name,flush=True)


if __name__=="__main__":
    main()
