"""Independently replay noise.csv, without the generator or its cache.

Fix the last sign and maximize signed projection energy via pair products.
Solve the normal equations on the minimizer. Compare every mean, uncertainty
estimate and large-error count.
"""
import csv
import gzip
from itertools import combinations
import json
from pathlib import Path
import sys

import numpy as np

HERE = Path(__file__).resolve().parent
PAIRS = np.array(list(combinations(range(7), 2)))
LEFT, RIGHT = PAIRS.T
SIGNS = 1 - 2 * ((np.arange(64)[:, None] >> np.arange(7)) % 2)
CROSS = (SIGNS[:, LEFT]*SIGNS[:, RIGHT]).T.astype(float)
USE = [-549550154884214, 191814165963000, -509826677790760, -633465635702122]


def matrices():
    def fetch(name):
        p = HERE/'certificates'/(name+'4.json.gz')
        with gzip.open(p, 'rt', encoding='utf-8') as f:
            return json.load(f)
    def normalize(r, a):
        x = np.array([*r['fixed'], a], float)
        return x/np.sqrt((x*x).sum(1))[:, None]
    c = fetch('random')
    a = [normalize(c, r) for r in (c['initial'], c['added'], USE)]
    for k in ['deleted', 'optimized']:
        z = fetch(k)
        a.append(normalize(z, z['initial']))
    return dict(zip(['original', 'including', 'joint', 'harmonic', 'optimized'], a, strict=True))


def loss(a, signals, noise, s):
    y = abs(signals @ a.T) + noise*(.5*s)
    y[y < 0] = 0.
    right = np.linalg.solve(a.T@a, a.T)
    h = (a@right)[LEFT, RIGHT]
    ix = ((y[:, LEFT]*y[:, RIGHT]*h)@CROSS).argmax(axis=1)
    z = (y*SIGNS[ix])@right.T
    alignment = np.where((signals*z).sum(1) < 0, -1, 1)
    diff = (z-alignment[:, None]*signals)/s
    return (diff*diff).sum(1)


def audit(file):
    with file.open(encoding='utf-8') as f:
        rows = list(csv.DictReader(f))
    frames = matrices()
    levels = [.0005, .002, .005, .01, .02, .05, .1, .2]
    keys = [(s, name) for s in levels for name in frames]
    if [(float(r['sigma']), r['design']) for r in rows] != keys:
        raise ValueError('inconsistent design order or noise levels')
    n = int(rows[0]['n'])
    if n <= 0 or n % 4096 or any(int(r['n']) != n for r in rows):
        raise ValueError('invalid counts')
    data = {k: [] for k in keys}
    for i in range(n//4096):
        rng = np.random.default_rng([2026122903, i])
        u = rng.standard_normal(4096*4).reshape(-1, 4)
        u = u/np.sqrt(np.sum(u*u, 1))[:, None]
        noise = rng.standard_normal(4096*7).reshape(-1, 7)
        for s, name in keys:
            data[s, name].append(loss(frames[name], u, noise, s))
        print('Independent replay', i+1, flush=True)

    def se(v):
        return np.sqrt(np.dot(v-v.mean(), v-v.mean())/(n*(n-1)))
    delta = 0.
    for row, (s, name) in zip(rows, keys, strict=True):
        v = np.concatenate(data[s, name])
        u = v-np.concatenate(data[s, 'original'])
        for value, field in [(v.mean(), 'mse_over_sigma2'), (se(v), 'se'),
                             (u.mean(), 'change_from_original'), (se(u), 'paired_se')]:
            e = abs(value-float(row[field]))
            if not e <= 5.2e-10:
                raise ValueError((name, s, field, e))
            delta = max(delta, e)
        if int(row['distance_above_0.2']) != np.count_nonzero(v > (.2/s)**2):
            raise ValueError((name, s, 'tail count'))
    print('Verified', len(rows), 'rows. Largest absolute discrepancy', delta)


if __name__ == '__main__':
    audit(Path(sys.argv[1]) if len(sys.argv) > 1 else HERE/'noise.csv')
