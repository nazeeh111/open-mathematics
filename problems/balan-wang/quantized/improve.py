"""Optimize unit-row designs for worst errors in the maximum data norm.

Numerical proposal stage. No local or global optimality claim. The resulting
integer directions can be certified with box.py, cell.py and audit.py.
"""
import argparse
from itertools import combinations,product
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
from cell import need,read,save,directions


def normalize(a):
    return a/np.linalg.norm(a,axis=1)[:,None]


def indices(n,m):
    return (np.array(list(combinations(range(n),m))),
            np.array([s+(1.,) for s in product([-1.,1.],repeat=m-1)]))


def profile(a,idx,detail=False):
    rows,signs = idx
    inv = np.linalg.inv(a[rows])
    z = signs@inv.transpose((0,2,1))
    d = np.einsum('ijk,ijk->ij',z,z)
    H = float(np.sqrt(d.max()))
    if not detail:
        return H
    return H,inv,z,d


def directions_at(a,idx,step,cap=650):
    """Linearize log inverse norms in a coordinate trust box.

    A block with large Frobenius norm need not have a single active
    corner. All near-maximizing corners are eligible for the bundle.
    """
    H,inv,z,d = profile(a,idx,True)
    n,m = a.shape
    take = np.flatnonzero(d.ravel() >= H*H*.94)
    if len(take)>cap:
        take = take[np.argsort(-d.ravel()[take],kind="stable")[:cap]]
    i,j = np.unravel_index(take,d.shape)
    vectors = z[i,j]
    coeff = -np.einsum('bi,bij->bj',vectors,inv[i])/d[i,j,None]
    labels = idx[0][i]
    grad = np.zeros((len(take),n,m))
    grad[np.arange(len(take))[:,None],labels] = coeff[:,:,None]*vectors[:,None,:]
    grad -= np.einsum('knm,nm->kn',grad,a)[:,:,None]*a[None,:,:]
    A = np.column_stack((grad.reshape(len(take),-1),-np.ones(len(take))))
    gap = -.5*np.log(d[i,j]/(H*H))
    c = np.zeros(a.size+1)
    c[-1]=1.
    solver = linprog(c,A_ub=A,b_ub=gap,bounds=[(-step,step)]*a.size+[(None,None)],
                     method="highs-ds")
    need(solver.success,"linearized search")
    delta = solver.x[:-1].reshape(a.shape)
    return H,delta,float(-solver.fun)


def improve(data,steps,work=None):
    a = np.array(directions(data),dtype=float)
    n,m = a.shape
    idx = indices(n,m)
    a = normalize(a)
    step = min(.02,1/(4*profile(a,idx)))
    seed = {"rows":data["rows"],"version":1}
    if work is not None:
        save(seed,work/"start.json")
    for k in range(steps):
        if step<1e-11:
            break
        path = work/f"step-{k:05d}.json" if work else None
        if path and path.exists():
            rec = read(path)
            new = np.asarray(rec["matrix"],dtype=float)
            size = float(rec["step"])
            need(new.shape==a.shape and np.isfinite(new).all() and size>0 and
                 np.max(np.abs(np.linalg.norm(new,axis=1)-1))<1e-12,"checkpoint")
            need(profile(new,idx)<=profile(a,idx)*(1+1e-12),"profile worsened")
            a,step = new,size
            continue
        old,delta,pred = directions_at(a,idx,step)
        try:
            new = normalize(a+delta)
            score = profile(new,idx)
        except np.linalg.LinAlgError:
            score = np.inf
        if score<old:
            a = new
            step = min(step*(1.45 if old/score-1>.5*pred else .8),.02)
        else:
            step *= .38
        if path:
            save({"matrix":a.tolist(),"step":step},path)
        if (k+1)%10==0 or k==0:
            print(k+1,"H estimate",format(min(old,score),".12g"),"step",format(step,".3g"),flush=True)
    raw = np.rint(a*10**13).astype(np.int64).tolist()
    return {"rows":raw}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("source",type=Path)
    p.add_argument("destination",type=Path)
    p.add_argument("--steps",type=int,default=60)
    p.add_argument("--work",type=Path)
    args = p.parse_args()
    need(args.steps>=0,"step count")
    out = improve(read(args.source),args.steps,args.work)
    save(out,args.destination)
    print("Proposal only. Run box.py and audit.py to verify it.")


if __name__=="__main__":
    main()
