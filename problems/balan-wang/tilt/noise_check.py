"""Recompute the paired data by an independent singular-value decomposition.

This code does not participate in the rigorous bound. It minimizes
the actual signed residual via the left null space in a reversed sign order.
"""
from pathlib import Path
import csv
import json

import numpy as np

BASE = Path(__file__).resolve().parent


def realize(path):
    obj = json.loads(path.read_text())
    m = np.asarray(obj["rows"],dtype=float)
    w = np.asarray(obj["weights"],dtype=float)
    u,_,v = np.linalg.svd(m*np.sqrt(w)[:,None],full_matrices=True)
    q = u[:,:m.shape[1]]@v
    cap = np.sqrt((q*q).sum(axis=1).max())
    return q/cap,u[:,m.shape[1]:],cap


def trial(model,truth,noise):
    a,k,_ = model
    vals = abs(truth@a.T)+noise
    vals[vals<0] = 0
    inv = np.linalg.pinv(a)
    size = a.shape[0]
    # Fix the last sign rather than the first. Squared loss ignores a
    # global sign, including for zero (clipped) measurements.
    signs = 1-2*((np.arange(2**(size-1))[:,None]>>np.arange(size))&1)
    chunks = []
    for part in np.array_split(vals,64):
        signed = part[:,None,:]*signs
        residual = signed@k
        winner = np.argmin(np.einsum("bsi,bsi->bs",residual,residual),axis=1)
        chunks.append(signed[np.arange(len(part)),winner]@inv.T)
    estimate = np.concatenate(chunks)
    alignment = np.where((truth*estimate).sum(axis=1)>=0,1,-1)
    return np.linalg.norm(estimate*alignment[:,None]-truth,axis=1)**2


def main():
    with (BASE/"noise.csv").open() as f:
        rows = list(csv.reader(f))[1:]
    peak = 0.
    count = 0
    for i,name in enumerate(("random-3","random-4","free-4","random-5","free-5")):
        models = [realize(BASE/d/(name+".json")) for d in ["records","../orbits/scale"]]
        n,m = models[0][0].shape
        stream = np.random.Generator(np.random.PCG64(812033+i))
        truth = stream.standard_normal((16384,m))
        truth /= np.sqrt((truth**2).sum(axis=1))[:,None]
        z = stream.standard_normal((16384,n))
        for sigma in [1e-4,1e-3,1e-2,5e-2]:
            row = rows[count]
            if row[0]!=name or float(row[1])!=sigma or len(row)!=8:
                raise ValueError("wrong trial")
            a,b = [trial(model,truth,sigma*z) for model in models]
            diff = b-a
            stats = np.array([models[0][2],models[1][2],np.sqrt(np.mean(a)),
                              np.sqrt(np.mean(b)),np.mean(diff),
                              np.sqrt(np.sum((diff-diff.mean())**2)/(16383*16384))])
            saved = np.asarray(row[2:],dtype=float)
            gap = np.max(np.abs(stats-saved))
            if not np.isfinite(gap) or gap>5e-10:
                raise ValueError((name,sigma,gap))
            peak = max(peak,gap)
            count += 1
    if len(rows)!=count:
        raise ValueError("unmatched output")
    print("Matched",count,"paired summaries, largest absolute discrepancy",peak)


if __name__=="__main__":
    main()
