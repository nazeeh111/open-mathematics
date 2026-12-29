"""Regenerate the fixed inputs and check, or repeat, the signed searches."""
import argparse
import csv
from pathlib import Path
import sys

import numpy as np

from audit import audit
from complete import solve, save, unit
from verify import read, verify, require

HERE = Path(__file__).resolve().parent
NAMES = tuple(f'{label}{d}' for d in (3, 4, 5)
              for label in ('even', 'random', 'deleted', 'optimized')
              if label != 'optimized' or d != 3)
SCALE = 100_000_000


def rounded(a):
    return np.rint(10**9*unit(a)).astype(np.int64).tolist()


def harmonic(n, d):
    theta = np.pi*np.arange(n)[:, None]*np.arange(1+d % 2, d, 2)/n
    a = np.hstack((np.cos(theta), np.sin(theta)))
    if d % 2:
        a = np.column_stack((np.full(n, 1/np.sqrt(2)), a))
    return rounded(a)


def inputs(name):
    d, label = int(name[-1]), name[:-1]
    rng = np.random.default_rng(1718+d)
    random = rounded(rng.normal(size=(2*d-1, d)))
    if label == 'even':
        return {'fixed': harmonic(2*d-2, d), 'initial': random[0]}
    if label == 'random':
        a = random
    elif label == 'deleted':
        a = harmonic(2*d-1, d)
    elif label == 'optimized':
        filename = {4: 'm4.json', 5: 'm5-refined.json', 6: 'm6.json'}[d]
        a = read(HERE.parent/'certificates'/'frames'/filename)['rows']
    else:
        raise ValueError(label)
    return {'fixed': a[1:], 'initial': a[0]}


def test(name, record, p):
    require(all(record[k] == v for k, v in p.items()), 'input drift '+name)
    v = verify(record)
    require(v['goal'] == 'including' and v['scale'] == SCALE, 'normalization')
    require(v['upper']-v['lower'] <= 2 and v['lower'] >= v['start'], 'bracket')
    require(audit(record) == (v['lower'], v['upper'], v['leaves']), 'audit')
    return v


def run(output=None):
    count = 0
    if output:
        output.mkdir(parents=True, exist_ok=True)
    writer = csv.writer(sys.stdout, lineterminator='\n')
    writer.writerow(['input', 'scale', 'old_lo', 'initial_lo', 'new_lo', 'including_hi',
                     'all_lo', 'all_hi', 'leaves', 'depth', 'width'])
    for name in NAMES:
        filename = name+'.json.gz'
        p = inputs(name)
        v = test(name, read(HERE/'certificates'/filename), p)
        count += v['leaves']
        if output:
            file = output/filename
            if not file.exists():
                fresh = solve(p, SCALE, 'including', output/(name+'.checkpoint.json'))
                test(name, fresh, p)
                save(file, fresh)
            u = test(name, read(file), p)
            require(min(u['upper'], v['upper']) > max(u['lower'], v['lower']), 'optimum mismatch')
        writer.writerow([name, SCALE, v['old'], v['before'], v['lower'], v['upper'],
                         min(v['old'], v['lower']), min(v['old']+1, v['upper']),
                         v['leaves'], v['depth'], v['width']])
        sys.stdout.flush()
    require(count == 624, 'leaf count')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repeat', type=Path, help='cache new proofs, resume and compare intervals')
    target = parser.parse_args().repeat
    if target:
        require(target.resolve() != (HERE/'certificates').resolve(), 'use a new directory')
    run(target)
