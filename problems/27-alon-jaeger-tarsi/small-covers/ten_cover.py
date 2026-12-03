"""Exact full-support bounds for the rank-at-most-ten one-extra-form theorem over F5."""
from itertools import product
from math import comb
from pathlib import Path
import json
import sys


def shell(n, i):
    return comb(n, i) * 4**i


def kraw(n, i, a):
    return sum((-1)**j * 4**(i-j) * comb(a,j) * comb(n-a,i-j)
               for j in range(max(0,i+a-n), min(i,a)+1))


def equations(t, relation):
    lengths = (t,t+1) if relation else (2*t+1,)
    indices = list(product(*(range(n+1) for n in lengths)))
    cells = [(side,p) for side in range(2) for p in indices]
    constraints, rhs = [], []
    for i in indices:
        row = [prod(kraw(n,h,a) for n,h,a in zip(lengths,i,p))
               if side == 0 else -5**t*int(p == i) for side,p in cells]
        constraints.append(row)
        rhs.append(0)
    for side in (0,1):
        if relation:
            for block,n in enumerate(lengths):
                for i in range(n+1):
                    row = [int(k == side and p[block] == i) for k,p in cells]
                    if side == 0 and block == 1:
                        total = (shell(n,i)+4*kraw(n,i,relation))//5
                    else:
                        total = shell(n,i) * (5 if side == 1 and block == 0 else 1)
                    constraints.append(row)
                    rhs.append(total)
        else:
            constraints.append([int(k == side) for k,p in cells])
            rhs.append(5**(t+side))
    bounds = []
    for side,p in cells:
        lower, upper = 0, min(5**(t+side),prod(shell(n,a) for n,a in zip(lengths,p)))
        if not any(p):
            lower = upper = 1
        elif relation and 0 in p:
            lower = upper = 4 if side == 1 and p == (0,relation) else 0
        elif sum(p) < (5 if side else 7):
            upper = 0
        bounds.append((lower,upper))
    objective = [int(side == 0 and p == lengths) for side,p in cells]
    return constraints, rhs, bounds, objective


def prod(values):
    total=1
    for x in values:
        total*=x
    return total


def evaluate(t, relation, cert):
    rows, rhs, bounds, objective = equations(t, relation)
    y, scale = cert["multipliers"], cert["scale"]
    if type(scale) is not int or scale <= 0 or len(y)!=len(rows) or any(type(w) is not int for w in y):
        raise ValueError("Invalid integer multipliers")
    total = sum(a*b for a,b in zip(y,rhs))
    for col,(lo,hi),obj in zip(zip(*rows),bounds,objective):
        residual = scale*obj-sum(a*b for a,b in zip(y,col))
        total += residual * (lo if residual>=0 else hi)
    if total<=0:
        raise ValueError("Failed positive lower bound")
    return total


def generate(t, relation):
    import numpy as np
    from scipy.optimize import linprog
    rows,rhs,bounds,obj=equations(t,relation)
    lengths = (t,t+1) if relation else (2*t+1,)
    scales=np.array([prod(shell(n,j) for n,j in zip(lengths,p))**0.5
                     for side in range(2) for p in product(*(range(n+1) for n in lengths))])
    mat=np.array(rows,dtype=float)*scales
    norm=np.max(abs(mat),axis=1)
    cost=np.array(obj)*scales
    cmax=max(cost)
    bounds=[(a/s,b/s) for (a,b),s in zip(bounds,scales)]
    res=linprog(cost/cmax,A_eq=mat/norm[:,None],b_eq=np.array(rhs)/norm,bounds=bounds,
                method='highs-ipm',options={'primal_feasibility_tolerance':1e-9})
    if not res.success: raise RuntimeError(res.message)
    scale=10**32
    data=dict(scale=scale,multipliers=[int(round(y*scale)) for y in res.eqlin.marginals*cmax/norm])
    evaluate(t,relation,data)
    return data


if __name__=="__main__":
    path=Path(__file__).with_name("ten_cover.json")
    keys=[(t,0) for t in range(6,10)]+[(10,r) for r in range(5,12)]
    if sys.argv[1:]==["--generate"]:
        path.write_text(json.dumps({f"{t},{r}":generate(t,r) for t,r in keys},separators=(",",":"))+"\n")
    certs=json.loads(path.read_text())
    for t,r in keys:
        c=certs[f"{t},{r}"]
        print(t,r,evaluate(t,r,c),c["scale"])
