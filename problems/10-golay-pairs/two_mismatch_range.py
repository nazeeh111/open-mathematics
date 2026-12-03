"""Audit complete odd-half-length coverage from verified displacement receipts."""
from argparse import ArgumentParser
from collections import Counter
from functools import lru_cache
import hashlib
import json
from pathlib import Path

from antipodal_trace import components


def has_forbidden_prime(m):
    for p in range(3, m + 1, 4):
        if m % p == 0 and all(p % d for d in range(2, 1 + int(p**0.5))):
            return True
    return False


@lru_cache(None)
def counts(m):
    atoms = components(m)
    result = []
    for j in range(1, m//2 + 1):
        if any(selfrec and j % d for d, _, _, selfrec in atoms):
            result.append(0)
        else:
            result.append(1 << sum(r for d, _, r, _ in atoms if j % d))
    return result


def audit(limit, directory):
    report = {}
    for m in range(3, limit + 1, 2):
        if has_forbidden_prime(m):
            continue
        expected = counts(m)
        if not any(expected):
            continue
        ranges = []
        for path in directory.glob(f'{m}-*-*.json'):
            raw = path.read_bytes()
            row = json.loads(raw)
            assert path.name == f"{row['half']}-{row['begin']}-{row['end']}.json"
            assert row['half'] == m and row['witnesses'] == []
            ranges.append((row['begin'], row['end'], row['counts'],
                           hashlib.sha256(raw).hexdigest(), row['ordered_input_sha256']))
        total = Counter()
        cursor = 1
        checks = []
        for start, end, tally, receipt, inputs in sorted(ranges):
            if start != cursor or not start < end <= m//2 + 1:
                raise ValueError(f'gap or overlap for half-length {m} at {cursor}')
            assert tally['displacements'] == end - start
            assert tally['ordered_folds'] == sum(expected[start-1:end-1])
            assert 2*(tally.get('consistent', 0) + tally.get('inconsistent', 0)) == tally['ordered_folds']
            assert tally.get('ordinary_pairs', 0) == 0
            checks.append([start, end, receipt, inputs])
            total.update(tally)
            cursor = end
        if cursor != m//2 + 1:
            raise ValueError(f'incomplete half-length {m} at {cursor}')
        report[m] = dict(counts=dict(total), ranges=checks)
    return dict(maximum_odd_half=limit, results=report)


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('limit', type=int)
    p.add_argument('directory', type=Path)
    args = p.parse_args()
    print(json.dumps(audit(args.limit, args.directory), indent=2, sort_keys=True))
