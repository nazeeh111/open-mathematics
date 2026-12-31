"""Find a list of at most n blocks for the simultaneous row-scaling test.

The default path uses a fixed field (equal squared row lengths after scaling)
and exact conditional means. A --trial file can supply the improved field and
active sets from the companion minimum-volume optimizer. Only the verified
output bound is claimed for these fast methods. They do not implement the
large worst-case polynomial construction of the paper.
"""
import argparse
from fractions import Fraction as F
from math import gcd,lcm,prod
import json
from pathlib import Path
import os
import tempfile

from verify import verify, need, rows_of, block, weights, show


def dot(u,v):
    return sum(x*y for x,y in zip(u,v,strict=True))


def reduce_exact(x,y):
    q,r = divmod(x,y)
    need(not r,"inexact fraction-free elimination")
    return q


def det(rows):
    """Integer determinant by pivoted fraction-free elimination."""
    a = [list(row) for row in rows]
    sign = p = 1
    for k in range(len(a)-1):
        i = next((j for j in range(k,len(a)) if a[j][k]),None)
        if i is None:
            return 0
        if i!=k:
            a[k],a[i]=a[i],a[k]
            sign=-sign
        t = a[k][k]
        for u in a[k+1:]:
            for j in range(k+1,len(a)):
                u[j] = reduce_exact(t*u[j]-u[k]*a[k][j],p)
        p = t
    return sign*a[-1][-1]


def common(v):
    d = lcm(*(x.denominator for x in v))
    z = [int(x*d) for x in v]
    g = gcd(*z)
    need(g>0,"nonzero list")
    return [x//g for x in z]


def inclusion(rows,w):
    """Gram adjugate, computed independently of the deletion verifier."""
    m = len(rows[0])
    cols = list(zip(*rows))
    mat = [[sum(t*u*v for t,u,v in zip(w,left,right,strict=True))
            for right in cols] for left in cols]
    a = [r+[int(i==j) for j in range(m)] for i,r in enumerate(mat)]
    p = 1
    for k in range(m):
        c = a[k][k]
        need(c>0,"rank")
        for j,row in enumerate(a):
            if j!=k:
                d = row[k]
                a[j] = [reduce_exact(c*x-d*y,p) for x,y in zip(row,a[k],strict=True)]
        p = c
    adj = [r[m:] for r in a]
    q = [F(t*dot(r,[dot(s,r) for s in adj]),p) for r,t in zip(rows,w,strict=True)]
    need(all(0<=x<=1 for x in q) and sum(q)==m,"marginals")
    return q


def mean_block(rows,w,required,allowed,moves=1):
    """Condition on a face of the hypersimplex. Select by a conditional mean.

    Projecting off required rows can use any basis of the
    common kernel. All volume comparisons in these coordinates have the
    same omitted multiplier. Each elimination uses exact integers.
    """
    n,m = len(rows),len(rows[0])
    need(set(required)<=set(allowed) and len(required)<=m<=len(allowed),"face")
    # Greedy inclusion with smallest leverage under squared volumes. The
    # smallest inclusion probability is <= h/N, its uniform counterpart.
    # Given one of the labels, repeat after contracting its row.
    selected = list(required)
    a = [list(r) for r in rows]
    ids = list(range(n))
    left = [j for j in allowed if j not in selected]
    todo = list(required)
    previous = 1
    while todo or len(selected)<m:
        if todo:
            k = todo.pop(0)
        else:
            h = m-len(selected)
            if h==len(left):
                selected.extend(left)
                break
            pi = inclusion([a[j] for j in left],[w[j] for j in left])
            i = min(range(len(left)),key=lambda j:pi[j])
            k = left.pop(i)
            selected.append(k)
        v = a[k]
        pivot = next((i for i,t in enumerate(v) if t),None)
        need(pivot is not None,"singular contraction; need full spark")
        if len(v)==1:
            break
        # Fraction-free Schur complement. Each new coordinate is a
        # bordered minor, with row and pivot columns kept in selection
        # order. Sylvester's identity makes the division exact, including
        # when the pivot is negative or not in the first column.
        ids = [i for i in ids if i!=k and (i in left or i in todo)]
        for i in ids:
            u = a[i]
            a[i] = [reduce_exact(v[pivot]*x-u[pivot]*v[j],previous)
                    for j,x in enumerate(u) if j!=pivot]
        previous = v[pivot]
    fixed = set(required)
    basis = tuple(sorted(selected))
    score = lambda b: det([rows[i] for i in b])**2*prod(w[i] for i in b)
    value = score(basis)
    need(value>0,"zero volume; need full spark for search")
    for _ in range(moves):
        best = (value,basis)
        for i in basis:
            if i not in fixed:
                for j in allowed:
                    if j not in basis:
                        b = tuple(sorted(set(basis)-{i}|{j}))
                        best = min(best,(score(b),b))
        need(best[0]>0,"zero exchange; need full spark for search")
        if best[0]>=value:
            break
        value,basis = best
    return basis


def decompose(p,m,pick):
    """Realize inclusion marginals by a probability law on <= n blocks."""
    total = F(1)
    q = p[:]
    mass = {}
    while total:
        forced = [i for i,x in enumerate(q) if x==total]
        allowed = [i for i,x in enumerate(q) if x>0]
        b = tuple(pick(forced,allowed,q))
        need(len(b)==len(set(b))==m and set(forced)<=set(b)<=set(allowed),"basis")
        amount = min(x if i in b else total-x for i,x in enumerate(q))
        need(amount>0 and b not in mass,"progress")
        mass[b] = amount
        total -= amount
        for j in b:
            q[j] -= amount
    need(len(mass)<=len(p) and not any(q),"decomposition")
    return mass


def dependency(keys,n):
    """Use rational elimination to find an affine dependence of indicators."""
    columns = {}
    for k,b in enumerate(keys):
        v = [F(int(i in b)) for i in range(n)]
        coeff = [F(int(k==i)) for i in range(len(keys))]
        for i in range(n):
            if not v[i]:
                continue
            if i not in columns:
                u = v[i]
                columns[i] = [x/u for x in v],[x/u for x in coeff]
                break
            a,c = columns[i]
            u = v[i]
            v = [x-u*y for x,y in zip(v,a,strict=True)]
            coeff = [x-u*y for x,y in zip(coeff,c,strict=True)]
        else:
            need(not any(v) and any(coeff) and not sum(coeff),"null vector")
            return coeff
    raise ValueError("expected dependent indicators")


def compress(rows,w,mass):
    """Preserve all marginals, never increase the arithmetic objective."""
    n = len(rows)
    cost = {b:det([rows[i] for i in b])**2*prod(w[i] for i in b) for b in mass}
    need(min(cost.values())>0,"zero determinant")
    while len(mass)>n:
        keys = sorted(mass)[:n+1]
        v = dependency(keys,n)
        if dot(v,[cost[b] for b in keys])>0:
            v = [-x for x in v]
        step = min(mass[b]/(-x) for x,b in zip(v,keys,strict=True) if x<0)
        for b,x in zip(keys,v,strict=True):
            mass[b] += step*x
            if not mass[b]:
                del mass[b]


def complete(rows,w,p,dual):
    """Extend the trial law with the minimum possible residual mass."""
    n,m = len(rows),len(rows[0])
    masses = {}
    need(type(dual) is list and dual,"trial support")
    for term in dual:
        need(type(term) is list and len(term)==2 and type(term[1]) is int
             and term[1]>0,"trial contact")
        b = block(term[0],n,m)
        need(b not in masses,"duplicate support")
        masses[b] = term[1]
    total = sum(masses.values())
    c = [F(sum(v for b,v in masses.items() if j in b),total) for j in range(n)]
    keep = min([F(1)]+[u/v for pi,ci in zip(p,c,strict=True)
                for u,v in ((pi,ci),(1-pi,1-ci)) if v])
    out = {b:mass*keep/total for b,mass in masses.items() if keep}
    if keep<1:
        residual = [(u-keep*v)/(1-keep) for u,v in zip(p,c,strict=True)]
        def pick(forced,allowed,q):
            return tuple(sorted(sorted(allowed,key=lambda j:-q[j])[:m]))
        for b,x in decompose(residual,m,pick).items():
            out[b] = out.get(b,0)+(1-keep)*x
    compress(rows,w,out)
    return out


def solve(src,trial=None,moves=1):
    rows = rows_of(src)
    n,m = len(rows),len(rows[0])
    need(type(moves) is int and moves>=0,"nonnegative moves")
    if trial is not None:
        need(rows_of(trial)==rows,"trial directions")
        w = list(weights(trial.get("weights"),n))
        p = inclusion(rows,w)
        mass = complete(rows,w,p,trial.get("dual"))
    else:
        w = common([F(1,dot(r,r)) for r in rows])
        p = inclusion(rows,w)
        mass = decompose(p,m,lambda fixed,possible,q:
                         mean_block(rows,w,fixed,possible,moves))
    need(sum(mass.values())==1 and
         all(sum(t for b,t in mass.items() if i in b)==p[i] for i in range(n)),
         "inclusion law")
    keys = sorted(mass)
    parts = common([mass[k] for k in keys])
    result = dict(format="uniform-volume-1",contacts=[
        dict(weights=w,block=list(b),mass=t) for b,t in zip(keys,parts,strict=True)])
    need(verify(src,result)["balanced"],"independent balance test")
    return result


def save(record,out):
    content = json.dumps(record,sort_keys=True,indent=2)+"\n"
    if out.exists():
        need(out.read_text()==content,"different output already exists")
        return
    with tempfile.NamedTemporaryFile("w",dir=out.parent,prefix=".partial-",delete=False) as f:
        tmp = Path(f.name)
        try:
            f.write(content)
        except BaseException:
            tmp.unlink(missing_ok=True)
            raise
    try:
        os.link(tmp,out)
    finally:
        tmp.unlink(missing_ok=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("source",type=Path)
    ap.add_argument("output",type=Path)
    ap.add_argument("--trial",type=Path)
    ap.add_argument("--moves",type=int,default=1)
    opt = ap.parse_args()
    a = json.loads(opt.source.read_text())
    proposal = json.loads(opt.trial.read_text()) if opt.trial else None
    need(opt.trial is None or type(proposal) is dict,"trial file")
    need(opt.trial is None or opt.moves==1,"--moves applies to the direct search")
    value = solve(a,proposal,opt.moves)
    save(value,opt.output)
    print("verified",len(value["contacts"]),"contacts, saving at least",
          show(verify(a,value)["saving"]),"bits")


if __name__=="__main__":
    main()
