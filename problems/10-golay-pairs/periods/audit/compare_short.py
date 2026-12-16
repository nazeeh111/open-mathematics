#!/usr/bin/env python3
"""Compare complete groups from alternate.cpp (no template slices).

The order of singleton starts and node count depend on the traversal.
Compare exact multiplicities of all other fields including every passing hit.
"""
import argparse
from collections import Counter
from pathlib import Path

BASE = Path(__file__).resolve().parent

def groups(path):
    pending, result = [], {}
    for line in path.read_text().splitlines():
        tag, *data = line.split()
        z = list(map(int, data))
        if tag == 'hit':
            if len(z) not in (23,25):
                raise ValueError(('hit format', line))
            pending.append((*z[:7], *sorted(z[7:-1]), z[-1]))
            continue
        if tag != 'end' or len(z) != 8:
            raise ValueError(('bad record', line))
        k, f, nt, starts, small, visits, leaves, hits = z
        if (k,f) in result or hits != len(pending) or nt*k != starts:
            raise ValueError(('bad summary', line))
        if any(hit[:2] != (k, 4 if f==7 else f) for hit in pending):
            raise ValueError(('foreign hit', line))
        result[k,f] = ((nt,starts,small,leaves,hits), Counter(pending))
        pending = []
    if pending or not result:
        raise ValueError('incomplete file')
    return result

if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('runs', type=Path, nargs='+')
    ap.add_argument('--reference', type=Path, default=BASE.parent/'records/collisions.txt')
    ap.add_argument('--complete', action='store_true', help='Require all reference groups')
    args = ap.parse_args()
    reference, seen = groups(args.reference), {}
    for path in args.runs:
        for key, values in groups(path).items():
            if key in seen or key not in reference:
                raise ValueError(('bad group', key))
            if values != reference[key]:
                raise ValueError(('disagreement', key, values, reference[key]))
            seen[key] = values
    if args.complete and reference.keys() != seen.keys():
        raise ValueError(('missing groups', sorted(reference.keys() - seen.keys())))
    print('matched groups', len(seen), 'of', len(reference))
    print('templates starts smaller leaves hits',
          *(sum(z[0][i] for z in seen.values()) for i in range(5)))
    for k in sorted({key[0] for key in seen}):
        print(k, *(f for r,f in seen if r==k))
