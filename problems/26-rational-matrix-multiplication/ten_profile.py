"""Compute rational factor-list ranks on the modular ten-slot frontier."""

import argparse
from collections import Counter
from contextlib import nullcontext
import json
from math import gcd
from pathlib import Path

from eight_census import primitive
from local_rank import pack, rank


def integer_rank(rows):
    pivots = {}
    for row in rows:
        for i,pivot in sorted(pivots.items()):
            if row[i]:
                common = gcd(row[i],pivot[i])
                x,y = row[i]//common,pivot[i]//common
                row = [a*y-b*x for a,b in zip(row,pivot)]
                content = gcd(*row)
                if content > 1:
                    row = [a//content for a in row]
        if any(row):
            pivots[next(i for i,a in enumerate(row) if a)] = row
    return len(pivots)


def profile(seed, supports, filtered=None):
    terms = json.loads(seed.read_text())
    axes = [[primitive(v) for v in axis] for axis in zip(*terms)]
    modular = [[pack(v) for v in a] for a in axes]
    mod3_counts, rational_counts = Counter(), Counter()
    destination = filtered.open('w') if filtered else nullcontext(None)
    with supports.open() as data, destination as out:
        for line in data:
            ids = tuple(map(int,line.split()))
            mod3 = tuple(rank(axis[i] for i in ids) for axis in modular)
            rational = tuple(integer_rank(axis[i] for i in ids) for axis in axes)
            assert all(a <= b and a <= 8 for a,b in zip(mod3,rational))
            mod3_counts[mod3] += 1
            rational_counts[rational] += 1
            if out and max(rational) <= 8:
                out.write(line)
    print(seed, 'modular rank profile', sorted(mod3_counts.items()))
    print(seed, 'rational rank profile', sorted(rational_counts.items()))
    print(seed, 'all rational mode ranks at most 8:',
          sum(n for row,n in rational_counts.items() if max(row) <= 8))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('seed', type=Path)
    parser.add_argument('supports', type=Path)
    parser.add_argument('--filtered',type=Path)
    args = parser.parse_args()
    profile(args.seed,args.supports,args.filtered)
