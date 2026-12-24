"""Test monotonicity directly on the earlier, checked-in oracle implementations."""
from json import dumps
from pathlib import Path
import sys

PROBLEM = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(PROBLEM / directory / 'code') for directory in ('log-depth', 'direct')]
import oracle
from pointers import Oracle
from local_tests import Cover


def check(name, fn, n, x, y):
    labels = [int(fn(x)), int(fn(y))]
    if x & y != x or (x ^ y).bit_count() != 1 or y.bit_length() > n or labels != [1, 0]:
        raise ValueError(f'not a decreasing edge in {name}')
    print(dumps(dict(case=name, n=n, raised_bit=(x ^ y).bit_length()-1,
                     labels=labels, low_hex=hex(x)), sort_keys=True))


def main():
    p = Oracle(Cover(2, (frozenset({0}), frozenset({1}))), 2)
    check('pointer', p, p.dim, 0, 1)
    check('comparison', p, p.dim, 0, 1 << p.offset)
    check('balancing_bit', p.balanced, p.dim+1, 0, 1 << p.dim)
    g = oracle.fixture()
    # Raise just the least significant set bit in the cutoff word.
    check('log_depth', g, g.dim,
          (1 << g.z) | ((g.cut & (g.cut-1)) << (g.z+1)),
          (1 << g.z) | (g.cut << (g.z+1)))


if __name__ == '__main__':
    main()
