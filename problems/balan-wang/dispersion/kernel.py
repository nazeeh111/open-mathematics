"""Exact rank-one updates for the zero-exchange direct lists.

The initial adjugate comes from eliminating the Gram block of
[ G, X^T ; -X, 0 ]. Each subsequent entry is an integer sum of
products of minors. No enumeration of the square blocks is required.
"""
from fractions import Fraction as F
from pathlib import Path
from math import lcm, prod
import argparse
import json

from compact import common, decompose, reduce_exact, save
from verify import need, rows_of, verify, show


class State:
    """Total mass and symmetric kernel with all required weights removed."""
    def __init__(self,num,den,z,h):
        self.num,self.den,self.z,self.h = num,den,z,h

    def used(self,i):
        return self.num[i]*reduce_exact(self.h[i][i],self.den[i])

    def sub(self,k,include):
        """Remove k after requiring it or forbidding it."""
        t,d,z,h = self.num[k],self.den[k],self.z,self.h
        used = self.used(k)
        need(0<used<=z if include else 0<=used<z,"infeasible conditioning")
        # The stored mass includes the product of denominators on
        # free labels. Remove the factor d on each branch.
        r = {j:reduce_exact(x,d) for j,x in h[k].items()}
        v = r[k] if include else reduce_exact(z-used,d)
        labels = [i for i in h if i!=k]
        out = {i:{} for i in labels}
        a = -d if include else t
        for pos,i in enumerate(labels):
            left = a*r[i]
            row = h[i]
            for j in labels[pos:]:
                b = reduce_exact(v*row[j]+left*r[j],z)
                out[i][j] = out[j][i] = b
        return State(self.num,self.den,v,out)


def initial(rows,w,den=None):
    """Use multipliers w, or 1/den when w_i = lcm(den)/den_i."""
    n,m = len(rows),len(rows[0])
    # Fraction-free elimination with leading positive pivots.
    x = list(zip(*rows,strict=True))
    a = [[sum(t*u*v for t,u,v in zip(w,c,d,strict=True)) for d in x]+list(c)
         for c in x] + [[-u for u in r]+[0]*n for r in rows]
    prev = 1
    for k in range(m):
        v = a[k]
        pivot = v[k]
        need(pivot>0,"column rank")
        for u in a[k+1:]:
            mult = u[k]
            for j in range(k+1,n+m):
                u[j] = reduce_exact(pivot*u[j]-mult*v[j],prev)
        prev = pivot
    h = {i:{j:a[m+i][m+j] for j in range(n)} for i in range(n)}
    need(sum(w[i]*h[i][i] for i in h)==prev*m,"initial rank")
    if den is None:
        return State(w,[1]*n,prev,h)
    unit = lcm(*den)
    need(all(d>0 and d*t==unit for d,t in zip(den,w,strict=True)),"reciprocal weights")
    # Z has degree m in the field. H has degree m-1.
    scale = prod(den)
    z = reduce_exact(prev*scale,unit**m)
    div = unit**(m-1)
    return State([1]*n,den,z,{i:{j:reduce_exact(x*scale,div)
                 for j,x in a.items()} for i,a in h.items()})


def solve(data,weights=None):
    a = rows_of(data)
    n,m = len(a),len(a[0])
    den = [sum(t*t for t in r) for r in a] if weights is None else None
    w = weights if den is None else common([F(1,d) for d in den])
    need(len(w)==n and all(type(x) is int and x>0 for x in w),"positive integer weights")
    w = list(w)
    face = initial(a,w,den)
    p = [F(face.used(i),face.z) for i in range(n)]

    def select(required,allowed,_):
        nonlocal face
        free = set(allowed)-set(required)
        for i in sorted(set(face.h)-free):
            face = face.sub(i,i in required)
        need(set(face.h)==free,"nested faces")
        current = face
        block = list(required)
        while len(block)<m:
            if len(current.h)==m-len(block):
                block.extend(current.h)
                break
            k = min(current.h,key=lambda j:(current.used(j),j))
            block.append(k)
            current = current.sub(k,True)
        return tuple(sorted(block))

    mass = decompose(p,m,select)
    keys = sorted(mass)
    scale = common([mass[k] for k in keys])
    data_out = dict(format="uniform-volume-1",contacts=[
        dict(weights=w,block=list(k),mass=c) for k,c in zip(keys,scale,strict=True)])
    need(verify(data,data_out)["balanced"],"independent balance test")
    return data_out


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("source",type=Path)
    ap.add_argument("output",type=Path)
    ap.add_argument("--equal-weights",action="store_true",
                    help="keep all squared row multipliers at one")
    args = ap.parse_args()
    data = json.loads(args.source.read_text())
    w = [1]*len(rows_of(data)) if args.equal_weights else None
    rec = solve(data,w)
    save(rec,args.output)
    print(len(rec["contacts"]),"listed. Saving >=",show(verify(data,rec)["saving"]),"bits.")


if __name__=="__main__":
    main()
