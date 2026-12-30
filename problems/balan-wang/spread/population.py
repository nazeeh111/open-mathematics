"""Exhaustive finite tests for the uniform-core search. No floating point."""
import argparse
import csv
from fractions import Fraction
from itertools import combinations
import json
from math import comb, isqrt
from pathlib import Path
import sys

import core
import proof


HERE = Path(__file__).resolve().parent
D = 10**10


def above(g, block, value):
    """Is this block's least singular value strictly greater than value/D?"""
    a = [[D**2*g[i][j] - (value**2*g[i][i] if i == j else 0)
          for j in block] for i in block]
    old = 1
    for i, r in enumerate(a):
        if r[i] <= 0:
            return False
        for k in range(i+1, len(a)):
            for j in range(k, len(a)):
                v, error = divmod(r[i]*a[k][j] - a[k][i]*r[j], old)
                proof.require(not error, 'Gram elimination')
                a[k][j] = a[j][k] = v
        old = r[i]
    return True


def upper_root(mean):
    k = isqrt(mean.numerator*D**2//mean.denominator)
    return k+int(k*k*mean.denominator < mean.numerator*D**2)


def classify(square, floor):
    if square*D**2 <= 4*floor**2:
        return True
    proof.require(square*D**2 > 4*(floor+1)**2, 'unresolved threshold comparison')
    return False


def analyze(a, limits):
    n, m = len(a), len(a[0])
    floor = int(limits['floor_1e10'])
    witness = tuple(int(k) for k in limits['witness'].split())
    proof.require(n == 2*m-1 and 2 <= m <= 7 and floor > 0 and
                  len(witness) == m and tuple(sorted(set(witness))) == witness
                  and 0 <= witness[0] <= witness[-1] < n, 'limits')
    gram = [[sum(x*y for x, y in zip(l, r)) for l in a] for r in a]
    proof.require(not above(gram, witness, floor+1), 'omega upper')
    hits = set()
    for b in combinations(range(n), m):
        proof.require(above(gram, b, floor), 'omega lower')
        if not above(gram, b, 2*floor):
            hits.add(b)
        else:
            proof.require(above(gram, b, 2*(floor+1)), 'straddled window')
    # An independent uniform draw of N distinct blocks, testing the true smin.
    blocks = comb(n, m)
    random_rate = 1 - Fraction(comb(blocks-len(hits), m+1), comb(blocks, m+1))
    prob = 0
    found = 0
    eligible = 0
    total = 0
    mass = 0
    for h in combinations(range(n), m-2):
        total += 1
        candidates = list(core.trials(a, h))
        prob += classify(min(t[0] for t in candidates), floor)
        found += any(tuple(sorted(t[1])) in hits for t in candidates)
        eligible += any(set(h) <= set(b) for b in hits)
        v = min(t[0] for t in candidates)
        mass += (v.numerator*D**2 + v.denominator-1)//v.denominator
    proof.require(prob <= found == eligible, 'cyclic candidate coverage')
    return [blocks, len(hits), total, prob, found,
            random_rate.numerator*10**6//random_rate.denominator,
            upper_root(Fraction(mass, total*D**2))]


def table(root, selected):
    inputs = list(csv.DictReader((HERE/'limits.csv').read_text().splitlines()))
    known = {row['design'] for row in inputs}
    proof.require(len(known) == len(inputs) and
                  known == {p.stem for p in (root/'orbits/unit').glob('*.json')}
                  and set(selected) <= known, 'input list')
    w = csv.writer(sys.stdout, lineterminator='\n')
    w.writerow(['design','blocks','weak','cores','probe_hits','pair_hits',
                'uniform_blocks_ppm_floor','probe_rms_1e10_ceiling'])
    for row in inputs:
        key = row['design']
        if not selected or key in selected:
            a = json.loads((root/f'orbits/unit/{key}.json').read_text())['rows']
            w.writerow([key, *analyze(a, row)])
            sys.stdout.flush()


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root', type=Path, default=HERE.parent)
    parser.add_argument('designs', nargs='*')
    args = parser.parse_args()
    table(args.root, args.designs)
