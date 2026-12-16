"""Verify both prior cost ledgers and the strengthened arithmetic.

The general verification programs in the cited preprint establish the
cost bounds represented by these numbers. This test checks provenance,
parameter coverage and the subsequent arithmetic.
"""
from collections import defaultdict
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from runpy import run_path
from sys import argv

if not __debug__:
    raise RuntimeError('Use Python without -O')


def check(root):
    with (Path(__file__).with_name('cost.sha256')).open() as lines:
        for line in lines:
            tag, name = line.split()
            if sha256((root/name).read_bytes()).hexdigest() != tag:
                raise ValueError('Changed cost certificate '+name)
    helpers = run_path(str(root/'audit/coverage.py'))
    read = helpers['data']
    for which in ('', 'alternate-'):
        counter = defaultdict(list)
        helpers['rectangles'](read(root/'anc/rectangles.txt'),
                              read(root/'verified'/(which+'rows.txt')), counter)
        helpers['bands'](read(root/'anc/bands.txt'),
                         read(root/'verified'/(which+'regions.txt')), counter)
        assert {k: len(v) for k, v in counter.items()} == {
            'finite': 17639, 'free': 196, 'selection': 41,
            'bounded D': 16, 'unbounded D': 1}
        print(which.rstrip('-') or 'primary')
        for group, items in counter.items():
            lb, i = min(items)
            # The new lower estimate is applied at the actual (k,M).
            # Only k,M >= 4 rely on this step.
            assert lb >= 10**6 and F(lb, 10**9)+F(15, 100000) >= F(23, 20000)
            print(group, len(items), 'earlier margin in billionths', lb, 'at row', i)

    delta = F(23, 20000)
    # The three cases M=1,2,3 then the capacity bounds for M>=4.
    squared = [F(3, 512)**2/2, F(6, 2800)**2/2, F(1, 500)**2/3,
               F(1, 100)**2, F(1, 500)**2/2, F(6, 7*200)**2*F(4, 21)]
    assert min(squared) > delta**2
    print('All six boundary comparisons pass. Smallest squared bound', min(squared))


if __name__ == '__main__':
    check(Path(argv[1]) if len(argv) > 1 else Path(__file__).resolve().parents[2]/'monotonicity')
