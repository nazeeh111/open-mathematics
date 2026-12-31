"""Maximize the least squared determinant after row scaling and whitening.

Numerical search with an exact certificate. Works on the complete list of
maximal minors. The search uses NumPy and SciPy, the checker uses neither.
Rerun with --start and a fresh output file to polish a previous proposal.
"""
import argparse
from decimal import Decimal, localcontext
from fractions import Fraction as F
import json
import math
import os
from pathlib import Path
import tempfile

import numpy as np
from scipy.optimize import minimize, linprog, nnls
from scipy.special import logsumexp

from check import array, display, envelope, masses, need, verify


def integerize(values, scale):
    result = [max(1,int((v*scale).to_integral_value())) for v in values]
    d = math.gcd(*result)
    return [v//d for v in result]


def tilted(base, w):
    return {b:d*math.prod(w[i] for i in b) for b,d in base.items()}


def log_minimum(counts, local, x):
    """Minimize log Z(x) - min log mass. Add missed inequalities as needed."""
    n = local.shape[1]
    all_x = np.append(x,0.)
    y = counts+local@all_x
    chosen = np.argsort(y)[:min(len(y), 3*n)]
    guess = np.append(x,y.min())

    def fun(z):
        logits = counts+local[:,:-1]@z[:-1]
        total = logsumexp(logits)
        return float(total-z[-1]), np.append(np.exp(logits-total)@local[:,:-1],-1.)

    for _ in range(32):
        jac = np.column_stack((local[chosen,:-1], -np.ones(len(chosen))))
        off = counts[chosen]
        cons = {"type":"ineq","fun":lambda z: off+jac@z,"jac":lambda z:jac}
        res = minimize(fun,guess,jac=True,method="SLSQP",constraints=[cons],
                       options={"ftol":2e-13,"maxiter":300})
        if not np.isfinite(res.x).all() or max(abs(res.x[:-1])) > 600:
            break
        guess = res.x.copy()
        y = counts+local[:,:-1]@guess[:-1]
        violated = np.flatnonzero(y < guess[-1]-1e-9)
        if not len(violated):
            break
        old = len(chosen)
        chosen = np.union1d(chosen,violated[np.argsort(y[violated])[:2*n]])
        guess[-1] = y.min()
        if old == len(chosen):
            break
    return np.append(guess[:-1],0.)


def trial_duals(local, probs):
    """Numerical marginal matching. The rational calculation decides quality."""
    n = local.shape[1]
    p = probs@local
    near = np.flatnonzero(probs <= probs.min()*(1+1e-7))
    if len(near) == 1:
        return near,np.ones(1)
    # A sparse basic solution helps the high precision polishing step.
    a = local[near,:-1].T
    r = linprog(np.zeros(len(near)),A_eq=np.vstack((a,np.ones(len(near)))),
                b_eq=np.append(p[:-1],1.),method="highs")
    if r.success:
        d = r.x
    else:
        try:
            d,_ = nnls(local[near].T,p,maxiter=10*len(near))
        except RuntimeError:
            d = np.ones(len(near))
    pos = np.flatnonzero(d > 0)
    if not len(pos):
        return near[:1],np.ones(1)
    return near[pos],d[pos]/sum(d[pos])


def balanced(rows, start=None, steps=80, digits=11):
    n,m = array(rows)
    base = masses(rows,[1]*n)
    bases = list(base)
    design = np.zeros((len(bases),n))
    for j,b in enumerate(bases):
        design[j,list(b)] = 1.
    if start is not None:
        verify(start,{"rows":rows},digits)
    initial = (start["weights"] if start is not None else None)
    center = [math.log(w) for w in initial] if initial else [
        -math.log(sum(t*t for t in r)) for r in rows]
    logs = np.array([math.log(d) for d in base.values()])
    x = log_minimum(logs,design,np.array(center[:-1])-center[-1])
    logits = logs+design@x
    probs = np.exp(logits-logsumexp(logits))
    take,mu = trial_duals(design,probs)
    support = [bases[i] for i in take]
    size = 10**44
    with localcontext() as ctx:
        ctx.prec = 70
        w = integerize([Decimal(float(v-x.min())).exp() for v in x],size)
        y = integerize([Decimal(float(v)) for v in mu],size)
        best = None

        def retain(weights, dual):
            nonlocal best
            values = tilted(base,weights)
            low,high,_,_ = envelope(values,n,dual)
            quality = (low/high,low)
            if best is None or quality > best[0]:
                best = (quality, weights, dual)
            return values

        if start is not None:
            retain(start["weights"],{tuple(b):k for b,k in start["dual"]})
        # Refine a candidate support using exact integer probabilities.
        # The Newton systems are solved in double precision for increments.
        # A wrong active set can stall or be rejected without proving optimality.
        for j in range(steps+1):
            dual = dict(zip(support,y,strict=True))
            values = retain(w,dual)
            if best[0][0] > 1-F(1,10**30) or j == steps:
                break
            k = min(values,key=values.get)
            # Insert a missed active constraint after first reconciling
            # the current support. When dependent, walk to a simplex face.
            small = min(values[b] for b in support)
            big = max(values[b] for b in support)
            if (k not in support and values[k]*10**31 < small*(10**31-1)
                    and (big-small)*10**22 <= small):
                mat = np.array([[int(i in b) for i in range(n)] for b in support]).T
                col = np.array([int(i in k) for i in range(n)])
                coef = np.linalg.lstsq(mat,col,rcond=None)[0]
                if np.linalg.norm(mat@coef-col) < 1e-9:
                    keep = [i for i,u in enumerate(coef) if u>1e-11]
                    if not keep:
                        break
                    ratio = min(Decimal(y[i])/Decimal(float(coef[i])) for i in keep)
                    new = [Decimal(v)-ratio*Decimal(float(c)) for v,c in
                           zip(y,coef,strict=True)] + [ratio]
                    active = [i for i,z in enumerate(new) if z > Decimal(sum(y))*Decimal("1e-19")]
                    count = support+[k]
                    support = [count[i] for i in active]
                    y = integerize([new[i]/Decimal(sum(y)) for i in active],size)
                else:
                    support.append(k)
                    y.append(0)
            nvar = n-1
            j0 = max(range(len(y)),key=y.__getitem__)
            support[0],support[j0] = support[j0],support[0]
            y[0],y[j0] = y[j0],y[0]
            tot,cs = sum(values.values()),sum(y)
            c = np.array([[int(i in b) for i in range(nvar)] for b in support])
            h = c[1:]-c[0]
            if len(h) and np.linalg.matrix_rank(h) < len(h):
                break
            p = [F(sum(d for b,d in values.items() if i in b),tot) for i in range(nvar)]
            defect = [float(p[i]-F(sum(d for b,d in zip(support,y,strict=True)
                                       if i in b),cs)) for i in range(nvar)]
            old = values[support[0]]
            extra = [float((Decimal(values[b])/old).ln()) for b in support[1:]]
            probs = np.array([d/tot for d in values.values()])
            means = np.asarray(p,dtype=float)
            cov = (design[:,:-1].T*probs)@design[:,:-1]-np.outer(means,means)
            lhs = np.block([[cov,-h.T],[h,np.zeros((len(h),len(h)))]])
            try:
                dz = np.linalg.solve(lhs,-np.array(defect+extra))
            except np.linalg.LinAlgError:
                break
            if not np.isfinite(dz).all() or np.max(np.abs(dz)) > 1:
                break
            dx,dy = np.append(dz[:nvar],0.),dz[nvar:]
            alpha = [Decimal(t)/cs + Decimal(float(v)) for t,v in
                     zip(y,np.append(-np.sum(dy),dy),strict=True)]
            pos = [i for i,v in enumerate(alpha) if v>0]
            if not pos:
                break
            support = [support[i] for i in pos]
            y = integerize([alpha[i] for i in pos],size)
            nw = [Decimal(t)*Decimal(float(d)).exp() for t,d in zip(w,dx,strict=True)]
            w = integerize([v/min(nw) for v in nw],size)
        (_,w,dual) = best
    trial = np.array([[float(Decimal(t)/max(map(abs,r))) for t in r] for r in rows])
    ws = [v*max(map(abs,r))**2 for r,v in zip(rows,w,strict=True)]
    scaled = trial*np.sqrt(np.array([v/max(ws) for v in ws]))[:,None]
    q,_ = np.linalg.qr(scaled)
    weakest = min(bases,key=lambda b: np.linalg.svd(q[list(b)],compute_uv=False)[-1])
    return {"format":"volume-weight-1","rows":rows,"weights":w,"weak":list(weakest),
            "dual":[[list(b),d] for b,d in sorted(dual.items())]}


def publish(out, certificate):
    text = json.dumps(certificate,indent=2,sort_keys=True)+"\n"
    if out.exists():
        need(out.read_text()==text,"output name already in use")
        return
    with tempfile.NamedTemporaryFile("w",dir=out.parent,prefix=".draft-",delete=False) as f:
        temp = Path(f.name)
        try:
            f.write(text)
        except BaseException:
            temp.unlink(missing_ok=True)
            raise
    try:
        os.link(temp,out)
    finally:
        temp.unlink(missing_ok=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("source",type=Path,help="JSON with integer rows")
    ap.add_argument("output",type=Path)
    ap.add_argument("--start",type=Path)
    ap.add_argument("--steps",type=int,default=80)
    ap.add_argument("--digits",type=int,default=11)
    opt = ap.parse_args()
    need(opt.steps >= 0,"negative polishing count")
    src = json.loads(opt.source.read_text())
    need(type(src) is dict,"source object")
    prev = json.loads(opt.start.read_text()) if opt.start is not None else None
    need(opt.start is None or type(prev) is dict,"invalid restart file")
    record = balanced(src.get("rows"),prev,opt.steps,opt.digits)
    result = verify(record,src,opt.digits)
    publish(opt.output,record)
    display(result,opt.digits)


if __name__=="__main__":
    main()
