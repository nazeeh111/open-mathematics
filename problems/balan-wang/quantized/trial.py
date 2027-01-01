"""Paired simulation on the original and fitted seven-sensor designs.

Signals are uniform in the four-dimensional unit ball. Errors are injected
before clipping and rounding. The two designs share signals and errors.
"""
from itertools import product
from pathlib import Path
import csv
import sys
import json
import numpy as np

HERE = Path(__file__).resolve().parent
N = 16384
SEED = 481642
CASES = ((4,0.),(4,.5),(8,0.),(8,.5),(12,0.),(12,.5))
FIELDS = ("bits","budget_steps","trials","old_rmse","fit_rmse","old_p95","fit_p95",
          "mse_difference","paired_se","old_max","fit_max")


def designs():
    for f in (HERE.parent/"orbits/unit/random-4.json",HERE/"fitted.json"):
        a = np.asarray(json.loads(f.read_bytes())["rows"],dtype=float)
        yield a/np.linalg.norm(a,axis=1)[:,None]


def inputs():
    rng = np.random.Generator(np.random.PCG64(SEED))
    x = rng.standard_normal((N,4))
    x = x/np.linalg.norm(x,axis=1)[:,None]*rng.random((N,1))**.25
    return x,rng.uniform(-1,1,size=(N,7))


def quantize(x,noise,a,bits,k):
    L = (1<<bits)-1
    readings = np.abs(x@a.T)+noise*(k/L)
    return np.floor(np.clip(readings,0,1)*L+.5)/L


def reconstruct(a,observed):
    # Maximize energy of the signed projection. The input may contain
    # zero readings. Such signs do not change a candidate.
    q,r = np.linalg.qr(a)
    signs = np.asarray([(1.,)+s for s in product((1.,-1.),repeat=len(a)-1)])
    result = []
    for j in range(0,len(observed),128):
        d = observed[j:j+128,None,:]*signs
        coeff = d@q
        pick = np.argmax((coeff*coeff).sum(axis=-1),axis=1)
        best = coeff[np.arange(len(d)),pick]
        result.append(np.linalg.solve(r,best.T).T)
    return np.concatenate(result)


def errors(x,est):
    return np.minimum(((x-est)**2).sum(axis=-1),((x+est)**2).sum(axis=-1))


def run():
    out = csv.writer(sys.stdout,lineterminator="\n")
    out.writerow(FIELDS)
    x,z = inputs()
    a,b = designs()
    for bits,k in CASES:
        u,v = [errors(x,reconstruct(m,quantize(x,z,m,bits,k))) for m in (a,b)]
        diff = v-u
        stats = [np.sqrt(u.mean()),np.sqrt(v.mean()),np.quantile(np.sqrt(u),.95),
                 np.quantile(np.sqrt(v),.95),diff.mean(),diff.std(ddof=1)/np.sqrt(N),
                 np.sqrt(u.max()),np.sqrt(v.max())]
        out.writerow([bits,k,N]+[f"{f:.12g}" for f in stats])
        sys.stdout.flush()


if __name__=="__main__":
    run()
