"""Recompute the published paired experiments with a different least-squares solver."""
from pathlib import Path
import json
import csv
import numpy as np
import trial

HERE = Path(__file__).resolve().parent


def fit(a,data):
    # Direct residual minimization using a singular value decomposition.
    inv = np.linalg.pinv(a)
    best = np.full(len(data),np.inf)
    out = np.zeros((len(data),4))
    for k in range(64):
        s = np.array([1.]+[1.-2*((k>>i)&1) for i in range(5,-1,-1)])
        target = data*s
        y = target@inv.T
        cost = ((y@a.T-target)**2).sum(axis=1)
        better = cost<best
        out[better] = y[better]
        best[better] = cost[better]
    return out


def close(x,y):
    return np.isfinite(x) and np.isfinite(y) and abs(x-y)<=max(2e-14,1e-10*abs(x))


def run():
    cases = [(b,c) for b in (4,8,12) for c in (0.,.5)]
    with (HERE/"noise.csv").open() as inp:
        records = list(csv.DictReader(inp))
    rng = np.random.default_rng(481642)
    x = rng.normal(size=(16384,4))
    x *= (rng.random((16384,1))**.25)/np.linalg.norm(x,axis=1)[:,None]
    noise = rng.uniform(-1,1,size=(16384,7))
    u,v = trial.inputs()
    if np.max(np.abs(x-u))>1e-14 or not np.array_equal(noise,v):
        raise ValueError("signal/noise stream")
    worst = 0.
    for (bits,k),record in zip(cases,records,strict=True):
        if (int(record["bits"]),float(record["budget_steps"]),int(record["trials"]))!=(bits,k,len(x)):
            raise ValueError("case")
        L = (1<<bits)-1
        results = []
        for source in (HERE.parent/"orbits/unit/random-4.json",HERE/"fitted.json"):
            a = np.asarray(json.loads(source.read_bytes())["rows"],float)
            a /= np.sqrt((a*a).sum(axis=1))[:,None]
            raw = L*np.abs(x@a.T)+k*noise
            b = np.maximum(0,np.minimum(L,np.floor(raw+.5)))/L
            if not np.array_equal(b,trial.quantize(u,v,a,bits,k)):
                raise ValueError("quantized readings")
            y = fit(a,b)
            Y = trial.reconstruct(a,b)
            delta = np.minimum(np.linalg.norm(y-Y,axis=1),np.linalg.norm(y+Y,axis=1))
            worst = max(worst,float(delta.max()))
            if not np.isfinite(delta).all() or worst>1e-10:
                raise ValueError(("estimate mismatch",bits,k,worst))
            error = np.minimum(np.linalg.norm(x-y,axis=1),np.linalg.norm(x+y,axis=1))
            results.append(error)
        p,q = results
        diff = q*q-p*p
        metrics = [np.linalg.norm(p)/128,np.linalg.norm(q)/128,np.percentile(p,95),
                   np.percentile(q,95),diff.mean(),np.std(diff,ddof=1)/128,max(p),max(q)]
        for key,x0 in zip(trial.FIELDS[3:],metrics,strict=True):
            if not close(x0,float(record[key])):
                raise ValueError((key,x0))
        print("Matched",bits,"bits, noise budget in steps",k,flush=True)
    print("Largest disagreement up to sign",worst)


if __name__=="__main__":
    run()
