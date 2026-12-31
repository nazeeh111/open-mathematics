"""Stress the angular algorithm on explicit unit-row full-spark frames.

Generate the integer inputs and exact trial certificates locally. Only
the small summary table belongs to the benchmark. No data download.
"""
import argparse
import csv
from pathlib import Path
import json
from math import comb, isqrt
import sys

import core
import proof

PRIME = 65537
SEED = 92511


def source(m):
    if type(m) is not int or not 2 <= m <= PRIME//2:
        raise ValueError('dimension outside the construction')
    if any(PRIME % k == 0 for k in range(2, isqrt(PRIME)+1)):
        raise ArithmeticError('modulus')
    h = PRIME//2
    rows = [[(pow(i, k, PRIME)+h) % PRIME-h for k in range(m)]
            for i in range(1, 2*m)]
    return {'rows':rows}


def load_or_write(path, rec):
    if path.exists():
        proof.require(json.loads(path.read_text()) == rec, 'run mismatch')
    else:
        core.write(path, rec)


def trial(m, j, folder):
    target = folder/f'power-{m}-{SEED}-{j}.json'
    data = source(m)
    a = data['rows']
    load_or_write(folder/f'power-{m}.json', data)
    ids = core.sample(a, SEED, j)
    # A different signal can be a valid bound for the same core.
    # Match the complete generated trial before reporting a benchmark.
    expected = core.solve(a, ids)
    score = proof.verify(data, expected)['ray']
    load_or_write(target, expected)
    stored = json.loads(target.read_text())
    proof.require(stored == expected, 'different trial')
    proof.require(proof.verify(data, stored)['ray'] == score, 'trial quotient')
    return score


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('folder', type=Path)
    parser.add_argument('--count', type=int, default=3)
    parser.add_argument('sizes', type=int, nargs='*')
    args = parser.parse_args()
    proof.require(args.count > 0, 'number of trials')
    args.folder.mkdir(exist_ok=True, parents=True)
    w = csv.writer(sys.stdout, lineterminator='\n')
    w.writerow(['m','all_blocks','trials','pair_visits','best_index','omega_hi'])
    for m in args.sizes or [16, 32, 64]:
        scores = [trial(m, j, args.folder) for j in range(args.count)]
        t = min(range(args.count), key=scores.__getitem__)
        w.writerow([m,comb(2*m-1,m),args.count,(m+1)*args.count,t,
                    proof.endpoint(scores[t], 14, True)])
        sys.stdout.flush()


if __name__ == '__main__':
    main()
