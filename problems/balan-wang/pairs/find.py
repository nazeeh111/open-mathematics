"""Construct fixed pairs by marginal balancing, conditional means and row swaps.

The theorem has a separate polynomial existence proof. This practical search
returns only bounds checked on its output. Use --work to keep completed starts.
"""
from fractions import Fraction as F
from itertools import combinations
from math import gcd,exp
from pathlib import Path
import argparse
import json
import random

from certificate import need,layout,verify,rows_of,upper,split,four_volumes
from compact import save,det,reduce_exact
import kernel


def contract(a,shared):
    """Remove a prescribed row using an integer basis for its kernel."""
    if shared is None:
        return a
    row = a[shared]
    i = max(range(len(row)),key=lambda j:abs(row[j]))
    other = [k for k in range(len(row)) if k!=i]
    out = [[row[i]*r[k]-row[k]*r[i] for k in other] for j,r in enumerate(a) if j!=shared]
    scale = [gcd(*c) for c in zip(*out,strict=True)]
    need(min(scale)>0,"rank after contraction")
    return [[x//s for x,s in zip(r,scale,strict=True)] for r in out]


def balance(a):
    """Damped Newton iteration. All proposed weights are rechecked exactly."""
    import numpy as np
    n = len(a)
    top = [max(map(abs,r)) for r in a]
    need(min(top)>0,"zero projected row")
    x = np.array([[float(F(y,t)) for y in r] for r,t in zip(a,top,strict=True)])
    base,_ = np.linalg.qr(x,mode="reduced")
    y = np.zeros(n)
    def evaluate(v):
        q,r = np.linalg.qr(base*np.exp(v/2)[:,None],mode="reduced")
        p = q@q.T
        return 2*np.log(np.abs(np.diag(r))).sum()-.5*v.sum(),p
    for _ in range(90):
        value,p = evaluate(y)
        g = np.diag(p)-.5
        if np.max(abs(g))<5e-14:
            break
        h = np.diag(np.diag(p))-p*p
        delta = np.linalg.solve(h+1/n+np.eye(n)*1e-13,g)
        delta -= delta.mean()
        step = min(1,6/max(1,np.max(abs(delta))))
        for _ in range(36):
            y1 = y-step*delta
            need(np.isfinite(y1).all() and np.max(abs(y1))<650,"trial range")
            val1,p1 = evaluate(y1)
            if val1<=value-step*(g@delta)/8 or np.linalg.norm(np.diag(p1)-.5)<np.linalg.norm(g):
                break
            step /= 2
        else:
            break
        y = y1
    raw = [F(exp(float(t)))/(s*s) for t,s in zip(y,top,strict=True)]
    factor = (1<<52)/min(raw)
    return [round(x*factor) for x in raw]


def greedy(a,w):
    """Conditional means for two complementary choices under one field."""
    left = right = kernel.initial(a,w)
    block = []
    h = k = len(a)//2
    while h and k:
        best = None
        for i in left.h:
            u,v = left.used(i),right.used(i)
            take = u*(right.z-v)*k*k
            skip = (left.z-u)*v*h*h
            pick = min((take,i,0),(skip,i,1))
            if best is None or pick<best:
                best = pick
        score,i,side = best
        need(score>0,"singular completion, search requires full spark")
        if side==0:
            block.append(i)
            h -= 1
        else:
            k -= 1
        left = left.sub(i,side==0)
        right = right.sub(i,side==1)
    if h:
        block.extend(left.h)
    return tuple(sorted(block))


def chart(a,b,c):
    """Absolute determinant of b and all one-replacement volumes.

    Eliminate the first column block in [ B I ; C 0 ]. The lower right
    entries, up to signs, are the desired determinants by Cramer's rule.
    """
    r = len(b)
    u = [a[i][:]+[int(j==k) for j in range(r)] for k,i in enumerate(b)]
    u.extend(a[i][:]+[0]*r for i in c)
    prev = 1
    for k in range(r):
        j = next((l for l in range(k,r) if u[l][k]),None)
        need(j is not None,"singular block")
        u[k],u[j] = u[j],u[k]
        pivot = u[k][k]
        for row in u[k+1:]:
            t = row[k]
            for j in range(k+1,2*r):
                row[j] = reduce_exact(pivot*row[j]-t*u[k][j],prev)
        prev = pivot
    return abs(prev),[[abs(t) for t in row[r:]] for row in u[r:]]


def other(b,n):
    return tuple(i for i in range(n) if i not in b)


def improve(a,first,steps):
    b = tuple(first)
    for trial in range(steps+1):
        c = other(b,len(a))
        d,x = chart(a,b,c)
        e,y = chart(a,c,b)
        pairs = [(x[j][i]*y[i][j],k,l)
                 for i,k in enumerate(b) for j,l in enumerate(c)]
        value,k,l = min(pairs)
        need(value>0,"zero exchange")
        if value>=d*e or trial==steps:
            big,t,u = max(pairs)
            if big*value<(d*e)**2:
                t,u = k,l
            return b,t,u
        b = tuple(sorted(set(b)-{k}|{l}))


def exhaustive(a,objective="volume"):
    n = len(a)
    need(n<=20,"exhaustive option limited to 20 free rows")
    def volume(b):
        return abs(det([a[j] for j in b]))
    def score(b):
        return volume(b)*volume(other(b,n))
    choices = ((0,)+j for j in combinations(range(1,n),n//2-1))
    if objective=="volume":
        return min(choices,key=score)
    # Store each unordered split under the mask containing label 0.
    # Each directed edge and its reverse occur. Thus maximizing the
    # increase in the product includes every absolute exchange ratio.
    need(objective=="omega","exhaustive objective")
    full = (1<<n)-1
    masks = {sum(1<<i for i in b):score(b) for b in choices}
    need(min(masks.values())>0,"singular block")
    best = None
    numer,denom = 0,1
    for mask,base in masks.items():
        b = tuple(i for i in range(n) if mask>>i&1)
        c = other(b,n)
        peak = 0
        for i in b:
            for j in c:
                t = mask^(1<<i)^(1<<j)
                peak = max(peak,masks[t if t&1 else full^t])
        if peak*denom>numer*base:
            best,numer,denom = b,peak,base
    return best


def record(ids,w,shared,answer):
    b,i,j = answer
    first = [ids[k] for k in b]
    field = list(w)
    if shared is not None:
        first.append(shared)
        field.insert(shared,1)
    return {"format":"critical-pair-v1","first":sorted(first),"shared":shared,
            "exchange":[ids[i],ids[j]],"weights":field}


def generate(data,shared,steps=12,starts=1,exact=False,work=None,objective="volume",trial_weights=None):
    a = rows_of(data)
    ids = layout(len(a),len(a[0]),shared)
    need(type(exact) is bool,"exact option")
    x = contract(a,shared)
    need(type(starts) is int and starts>=1 and type(steps) is int and steps>=0,"search size")
    need(objective in ("omega","volume"),"objective")
    need(not exact or len(ids)<=20,"exhaustive option limited to 20 free rows")
    need(not exact or starts==1,"one exhaustive search suffices")
    if trial_weights is not None:
        need(type(trial_weights) is list and len(trial_weights)==len(ids)
             and all(type(t) is int and t>0 for t in trial_weights),"trial field")
    if work:
        work.mkdir(parents=True,exist_ok=True)
        save({"rows":a,"shared":shared,"steps":steps,"exact":exact},work/"input.json")
        field = work/"field.json"
        if field.exists():
            w = json.loads(field.read_text())
            need(type(w) is list and len(w)==len(ids) and all(type(v) is int and v>0 for v in w),
                 "saved field")
            need(trial_weights is None or w==trial_weights,"field mismatch")
        else:
            w = trial_weights if trial_weights is not None else balance(x)
            save(w,field)
    else:
        w = trial_weights if trial_weights is not None else balance(x)
    best = None
    top = None
    for attempt in range(starts):
        name = "exchange-exact.json" if exact and objective=="omega" else f"start-{attempt:06d}.json"
        dest = work/name if work else None
        if dest and dest.exists() and not exact:
            rec = json.loads(dest.read_text())
            verify(data,rec)
            need(rec["shared"]==shared,"different common row")
            block = tuple(ids.index(k) for k in rec["first"] if k!=shared)
            need(rec==record(ids,w,shared,improve(x,block,0)),
                 "saved entry differs from the best exchange for its split")
        else:
            if exact:
                first = exhaustive(x,objective)
            elif attempt==0:
                first = greedy(x,w)
            else:
                first = tuple(sorted(random.Random(attempt).sample(range(len(ids)),len(ids)//2)))
            rec = record(ids,w,shared,improve(x,first,0 if exact else steps))
        # At a common field the volume objective is ranked by the
        # product of two absolute determinants. The exchange ratio needs
        # four. Only the final certificate needs the shared Gram masses.
        _,b,c,i,j = split(rec,len(a),len(a[0]))
        need(rec==record(ids,w,shared,([ids.index(k) for k in b if k!=shared],
                                      ids.index(i),ids.index(j))),"different field or format")
        d,e,h,k = four_volumes(a,b,c,i,j)
        if dest:
            save(rec,dest)
        key = (F(min(d*e,h*k),max(d*e,h*k)),d*e)
        if objective=="volume":
            key = key[::-1]
        if top is None or key<top:
            best,top = rec,key
    verify(data,best)
    return best


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("source",type=Path)
    ap.add_argument("output",type=Path)
    ap.add_argument("--shared",type=int,help="common label for odd row counts (default 0)")
    ap.add_argument("--steps",type=int,default=12,help="maximum exchanges from each start")
    ap.add_argument("--starts",type=int,default=1)
    ap.add_argument("--exact",action="store_true",help="try all splits of at most 20 free labels")
    ap.add_argument("--objective",choices=["volume","omega"],default="volume")
    ap.add_argument("--work",type=Path,help="resume or store complete starts in this directory")
    opt = ap.parse_args()
    data = json.loads(opt.source.read_text())
    rows = rows_of(data)
    shared = 0 if opt.shared is None and len(rows)%2 else opt.shared
    rec = generate(data,shared,opt.steps,opt.starts,opt.exact,opt.work,opt.objective)
    save(rec,opt.output)
    r = verify(data,rec)
    print("Smaller volume / RMS <=",upper(r["volume4"],4))
    print("Omega / largest row length <=",upper(r["omega2"],2))


if __name__=="__main__":
    main()
