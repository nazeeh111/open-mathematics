"""Construct and verify compact witnesses, then compare to exhaustive ratios."""
import argparse
import csv
from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path
import sys

import proof
import separate
from storage import publish

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent


def files(base):
    for p in sorted((base/'orbits/unit').glob('*.json')):
        yield p.stem, p
    for m in (8, 9, 10):
        key = 'm8-refined' if m == 8 else f'm{m}'
        yield f'free-{m}', base/f'certificates/frames/{key}.json'


def exact(a):
    """Use direct independent determinants. Feasible only in small dimensions."""
    n, m = len(a), len(a[0])
    lengths = [proof.norm2(row) for row in a]
    extreme_lo = extreme_hi = None
    ratio = Fraction(1)
    stars = {}
    for ids in combinations(range(n), m):
        den = 1
        for i in ids:
            den *= lengths[i]
        d = proof.determinant([a[i] for i in ids])
        proof.require(d != 0, 'rank-deficient block')
        q = Fraction(d*d, den)
        if extreme_lo is None or q < extreme_lo:
            extreme_lo = q
        if extreme_hi is None or q > extreme_hi:
            extreme_hi = q
        for i in range(m):
            label = ids[:i]+ids[i+1:]
            if label not in stars:
                stars[label] = [q, q]
            else:
                star = stars[label]
                if q < star[0]:
                    star[0] = q
                if q > star[1]:
                    star[1] = q
    for small, large in stars.values():
        if large/small > ratio:
            ratio = large/small
    return extreme_hi/extreme_lo, ratio


def update(record, path):
    text = json.dumps(record, indent=2, sort_keys=True)+'\n'
    if path.exists():
        proof.require(text == path.read_text(), f'existing file differs {path}')
    else:
        publish(path, text)


def table(root, output, *, rebuild=False, compare=False, keys=()):
    writer = csv.writer(sys.stdout, lineterminator='\n')
    writer.writerow(['design','rounded_lo','extremes_lo','exchange_lo','ray_hi',
                     'omega_hi','range_hit','exchange_hit'])
    targets = [(key, p) for key, p in files(root) if not keys or key in keys]
    proof.require(not keys or set(keys) == {key for key, _ in targets}, 'unknown design')
    if rebuild:
        output.mkdir(parents=True, exist_ok=True)
    for key, path in targets:
        src = json.loads(path.read_text())
        a = separate.input_rows(src)
        dest = output/(key+'.json')
        if rebuild:
            rec = separate.solve(a)
            proof.verify(src, rec)
            update(rec, dest)
        data = proof.verify(src, json.loads(dest.read_text()))
        row = [key]
        for title in ('rounded','extremes','exchange','ray','omega_upper'):
            row.append(proof.endpoint(data[title], 10, title in ('ray','omega_upper')))
        if compare and len(a[0]) <= 7:
            gap, edge = exact(a)
            proof.require(gap >= data['extremes'] and edge >= data['exchange'],
                          'full search contradicts witness')
            row += [int(gap == data['extremes']), int(edge == data['exchange'])]
        else:
            row += ['', '']
        writer.writerow(row)
        sys.stdout.flush()


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root', type=Path, default=ROOT)
    parser.add_argument('--output', type=Path, default=HERE/'records')
    parser.add_argument('--rebuild', action='store_true')
    parser.add_argument('--compare', action='store_true', help='exhaust dimensions up to 7')
    parser.add_argument('designs', nargs='*')
    args = parser.parse_args()
    table(args.root, args.output, rebuild=args.rebuild, compare=args.compare, keys=args.designs)
