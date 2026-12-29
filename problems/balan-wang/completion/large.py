"""Verify the four six-dimensional examples with both readers.

Use --repeat DIRECTORY to build alternative proofs and recheck them.
The signed search can take substantially longer than reading a certificate.
"""
import argparse
import csv
from pathlib import Path
import sys

from audit import audit
from compact import compact
from examples import inputs, solve, save
from verify import require, read, verify


BASE = Path(__file__).resolve().parent
ORDER = ('even6', 'random6', 'deleted6', 'optimized6')
SCALE = 10**6


def inspect(record, problem):
    require(all(record[k] == v for k, v in problem.items()), 'inputs')
    x = verify(record)
    require(x['d'] == 6 and x['n'] == 10 and x['scale'] == SCALE and
            x['goal'] == 'including' and x['upper']-x['lower'] <= 2 and
            x['lower'] >= x['start'], 'bracket')
    require((x['lower'], x['upper'], x['leaves']) == audit(record), 'independent reader')
    return x


def run(cache=None, directory=BASE/'large'):
    if cache:
        require(cache.resolve() != directory.resolve(), 'use a separate cache')
        cache.mkdir(parents=True, exist_ok=True)
    w = csv.writer(sys.stdout, lineterminator='\n')
    w.writerow(['input', 'scale', 'old_lo', 'initial_lo', 'new_lo', 'including_hi',
                'all_lo', 'all_hi', 'leaves', 'depth', 'width'])
    for name in ORDER:
        file = directory/(name+'.json.gz')
        problem = inputs(name)
        v = inspect(read(file), problem)
        if cache is not None:
            target = cache/file.name
            if not target.exists():
                raw = cache/(name+'-original.json.gz')
                if not raw.exists():
                    data = solve(problem, SCALE, 'including', cache/(name+'-search.json'))
                    save(raw, data)
                save(target, compact(read(raw)))
            other = inspect(read(target), problem)
            require(min(other['upper'], v['upper']) > max(other['lower'], v['lower']),
                    'inconsistent independent optimizations')
        w.writerow([name, SCALE, v['old'], v['before'], v['lower'], v['upper'],
                    min(v['old'], v['lower']), min(v['old']+1, v['upper']),
                    v['leaves'], v['depth'], v['width']])
        sys.stdout.flush()


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--repeat', type=Path, help='fresh search directory with checkpoints')
    run(p.parse_args().repeat)
