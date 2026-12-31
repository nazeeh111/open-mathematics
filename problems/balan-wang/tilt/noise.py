"""Paired synthetic amplitude experiment, separate from the integer proofs.

Enumerate all signs up to global reversal. Measurements are clipped after
adding independent Gaussian errors. Each transformed sensing matrix has
maximum row length one, and all signals have Euclidean length one.
"""
from itertools import product
from pathlib import Path
import argparse
import csv
import json
import sys

import numpy as np

ROOT = Path(__file__).resolve().parent
CASES = ("random-3","random-4","free-4","random-5","free-5")
SIGMA = (0.0001,0.001,0.01,0.05)
N = 16384
SEED = 812033
FIELDS = ("design","sigma","volume_cap","alternative_cap",
          "volume_rmse","alternative_rmse","difference_mse","paired_se")


def inputs(name):
    def load(folder):
        return json.loads((ROOT/folder/(name+".json")).read_text())
    one,two = load("records"),load("../orbits/scale")
    if one["rows"] != two["rows"]:
        raise ValueError("direction mismatch")
    return one,two


def matrices(rec):
    # The positive square root fixes the common signal coordinates.
    x = np.asarray(rec["rows"],dtype=float)
    w = np.asarray(rec["weights"],dtype=float)
    a = x*np.sqrt(w/w.max())[:,None]
    val,v = np.linalg.eigh(a.T@a)
    q = a@(v@np.diag(1/np.sqrt(val))@v.T)
    if not np.allclose(q.T@q,np.eye(q.shape[1]),atol=1e-10,rtol=0):
        raise ValueError("unstable numerical whitening")
    return q,float(np.linalg.norm(q,axis=1).max())


def errors(q,r,sig,x,noise):
    b = np.maximum(0,np.abs(x@q.T)/r+sig*noise)
    signs = np.array([(1,*v) for v in product((1,-1),repeat=q.shape[0]-1)])
    err = []
    # Least residual equals data energy minus projected signed energy.
    for j in range(0,len(b),128):
        data,truth = b[j:j+128],x[j:j+128]
        proj = (data[:,None,:]*signs)@q
        index = np.argmax(np.sum(proj**2,axis=2),axis=1)
        est = r*proj[np.arange(len(data)),index]
        err.append(np.minimum(np.sum((est-truth)**2,axis=1),
                              np.sum((est+truth)**2,axis=1)))
    return np.concatenate(err)


def generate():
    for idx,name in enumerate(CASES):
        recs = inputs(name)
        (q,r),(p,s) = map(matrices,recs)
        rng = np.random.default_rng(SEED+idx)
        x = rng.standard_normal((N,q.shape[1]))
        x /= np.linalg.norm(x,axis=1)[:,None]
        z = rng.standard_normal((N,q.shape[0]))
        for sig in SIGMA:
            a,b = errors(q,r,sig,x,z),errors(p,s,sig,x,z)
            delta = b-a
            yield (name,sig,r,s,np.sqrt(a.mean()),np.sqrt(b.mean()),
                   delta.mean(),delta.std(ddof=1)/np.sqrt(N))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.parse_args()
    out = csv.writer(sys.stdout,lineterminator="\n")
    out.writerow(FIELDS)
    for row in generate():
        out.writerow([row[0],row[1]]+[f"{x:.13g}" for x in row[2:]])
        sys.stdout.flush()


if __name__=="__main__":
    main()
