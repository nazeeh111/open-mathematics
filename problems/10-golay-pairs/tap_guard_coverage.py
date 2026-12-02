"""Exact covered area and pointwise coverage of union of affine sign guards.

The domain is the open triangle 0<x<y<1/2. Closed clipping gives the convex
hull of each conjunction. A strict inequality that touches that hull removes
its zero set; an identically tight strict inequality removes the whole hull.
Vertical strips are cut at hull vertices and all crossings of nonvertical
boundary segments. Within each strip the interval endpoints are affine in x,
in fixed order with constant endpoint flags. One midpoint slice detects even
a missing open edge and gives the exact area of that strip by midpoint
integration. Every critical x is tested separately to detect omitted vertical
segments or isolated points. This algorithm is independent of tap_chambers.
"""
from argparse import ArgumentParser
from bisect import bisect_left
from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations
import json
from pathlib import Path

HALF = F(1,2)
BASE = (((1,0,0),1),((-1,1,0),1),((0,-2,1),1))


def value(line,p):
    a,b,c=line
    return a*p[0]+b*p[1]+c


def clip(vertices, f):
    if not vertices:
        return []
    vals=[value(f,p) for p in vertices]
    if min(vals)>=0:
        return vertices
    if max(vals)<0:
        return []
    out=[]
    for j,(p,v) in enumerate(zip(vertices,vals)):
        k=(j+1)%len(vertices)
        if v>=0:
            out.append(p)
        w=vals[k]
        if v*w<0:
            q=vertices[k]
            out.append(tuple((v*b-w*a)/(v-w) for a,b in zip(p,q)))
    return list(dict.fromkeys(out))


@dataclass
class Patch:
    points: list
    excluded: list
    lowx: F
    highx: F
    lines: list
    vertical: list


def patch(guards):
    fs=[(tuple(f),s) for f,s in guards]+list(BASE)
    vs=[(F(0),F(0)),(HALF,HALF),(F(0),HALF)]
    for f,s in fs:
        if s not in (-1,0,1):
            raise ValueError("guard signs must be -1, 0, +1")
        if s>=0:
            vs=clip(vs,f)
        if s<=0:
            vs=clip(vs,tuple(-v for v in f))
        if not vs:
            return None
    excluded=[]
    for f,s in fs:
        if not s:
            continue
        vals=[value(f,p) for p in vs]
        if not any(vals):
            return None
        if 0 in vals:
            excluded.append(f)
    edges,vert=[],[]
    for i,p in enumerate(vs):
        q=vs[(i+1)%len(vs)]
        (x,y),(u,v)=sorted((p,q))
        if x==u:
            vert.append((x,min(y,v),max(y,v)))
        else:
            m=(v-y)/(u-x)
            edges.append((x,u,m,y-m*x))
    return Patch(vs,excluded,min(x for x,y in vs),max(x for x,y in vs),edges,vert)


def cut_points(patches):
    cuts={F(0),HALF}
    line_ranges=defaultdict(list)
    for p in patches:
        cuts.update(x for x,y in p.points)
        for l,r,m,b in p.lines:
            line_ranges[m,b].append((l,r))
    lines=[]
    for (m,b),rs in line_ranges.items():
        merged=[]
        for l,r in sorted(rs):
            if merged and l<=merged[-1][1]:
                merged[-1]=(merged[-1][0],max(r,merged[-1][1]))
            else:
                merged.append((l,r))
        lines.append((m,b,merged,[r for l,r in merged]))
    for (m,b,rs,ends),(n,c,ss,end2) in combinations(lines,2):
        if m==n:
            continue
        x=(c-b)/(m-n)
        if x<=0 or x>=HALF or x in cuts:
            continue
        i,j=bisect_left(ends,x),bisect_left(end2,x)
        if i<len(rs) and rs[i][0]<=x and j<len(ss) and ss[j][0]<=x:
            cuts.add(x)
    return sorted(cuts)


def slice_interval(p,x):
    if not p.lowx<=x<=p.highx:
        return None
    ys=[m*x+b for l,r,m,b in p.lines if l<=x<=r]
    for u,a,b in p.vertical:
        if u==x:
            ys.extend([a,b])
    lo,hi=min(ys),max(ys)
    def keep(y):
        return all(value(f,(x,y))!=0 for f in p.excluded)
    if not keep((lo+hi)/2):
        return None
    return lo,hi,keep(lo),keep(hi)


def slice_union(patches,x):
    raw=[seg for p in patches if (seg:=slice_interval(p,x)) is not None]
    raw.sort(key=lambda s:(s[0], not s[2],s[1]))
    merged=[]
    for lo,hi,lc,hc in raw:
        if merged and (lo<merged[-1][1] or lo==merged[-1][1] and (lc or merged[-1][3])):
            a,b,ac,bc=merged[-1]
            merged[-1]=(a,max(b,hi),ac or (a==lo and lc), (bc and b>=hi) or (hc and hi>=b))
        else:
            merged.append((lo,hi,lc,hc))
    total=sum((b-a for a,b,_,_ in merged),F(0))
    last=x
    for a,b,_,_ in merged:
        if last<a:
            return total,(x,(last+a)/2)
        if last==a and a>x:
            return total,(x,a)  # a point missing between two open endpoints
        last=b
    if last<HALF:
        return total,(x,(last+HALF)/2)
    return total,None


def coverage(guard_sets):
    patches=[p for g in guard_sets if (p:=patch(g)) is not None]
    cuts=cut_points(patches)
    area=F(0)
    witness=None
    for a,b in zip(cuts,cuts[1:]):
        length,w=slice_union(patches,(a+b)/2)
        area+=length*(b-a)
        if witness is None:
            witness=w
    for x in cuts[1:-1]:
        _,w=slice_union(patches,x)
        if witness is None:
            witness=w
    assert F(0)<=area<=F(1,8)
    return {"area":area,"fraction":area*8,"witness":witness,
            "complete":witness is None,"patches":len(patches),"cuts":len(cuts)}


def self_test():
    x=(4,0,-1)
    y=(0,8,-3)
    assert coverage([])["area"]==0
    assert coverage([[]])["complete"]
    assert coverage([[(x,1)]])["area"]==F(1,32)
    a=coverage([[(x,-1)],[(x,1)]])
    assert a["area"]==F(1,8) and a["witness"][0]==F(1,4)
    assert coverage([[(x,s)] for s in (-1,0,1)])["complete"]
    v=coverage([[(y,-1)],[(y,1)]])
    assert v["area"]==F(1,8) and v["witness"][1]==F(3,8)
    g=[[(f,s)] for f in (x,y) for s in (-1,1)]
    assert coverage(g)["witness"]==(F(1,4),F(3,8))
    g.append([(x,0),(y,0)])
    assert coverage(g)["complete"]
    # The two sloping bounds cross strictly inside their edges.
    g=[[((-2,1,0),-1)], [((1,2,-1),1)]]
    assert coverage(g)["area"]==F(3,40)
    return True


if __name__=="__main__":
    cli=ArgumentParser(description=__doc__)
    cli.add_argument("file",nargs="?",type=Path)
    cli.add_argument("--case",nargs=4,type=int)
    args=cli.parse_args()
    if args.file is None:
        assert self_test()
        print("Exact area, segment, vertex and complete-coverage controls passed.")
    else:
        with args.file.open() as f:
            recs=[json.loads(line) for line in f if line.strip()]
        cases=sorted({tuple(case) for rec in recs for case in rec["orbit"]})
        if args.case:
            cases=[tuple(args.case)]
        for case in cases:
            g=[r["guards"] for r in recs if list(case) in r["orbit"]]
            print(json.dumps({"case":case,**coverage(g)},default=str))
