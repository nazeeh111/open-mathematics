"""Verify an optimum for adding one real measurement. Python 3.10+, standard library.

All input directions are integer vectors divided by their own lengths. The
fixed array, the initial sensor and the new sensor are part of the proof.
No floating point, optimization package, or enabled assertions are needed.
"""
import argparse
from functools import lru_cache
import gzip
from itertools import combinations
import json
from math import isqrt, prod
from pathlib import Path


def require(ok, message):
    if not ok:
        raise ValueError(message)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def vector(row, d):
    require(type(row) is list and len(row) == d and
            all(type(i) is int for i in row) and any(row), 'nonzero integer direction required')


def pivot_test(rows, level, scale):
    """Is the last row singular value strictly above level / scale?

    Use the congruent integer form of DD^T - (level/scale)^2 I,
    then take successive positive pivots with exact divisions.
    """
    h = [[dot(x, y) * (scale**2 - (level**2 if i == j else 0))
          for j, y in enumerate(rows)] for i, x in enumerate(rows)]
    previous = 1
    while h:
        p = h[0][0]
        if p <= 0:
            return False
        next_h = []
        for r in h[1:]:
            a = []
            for x, y in zip(r[1:], h[0][1:], strict=True):
                val, rem = divmod(p*x - y*r[0], previous)
                require(not rem, 'inexact division')
                a.append(val)
            next_h.append(a)
        previous, h = p, next_h
    return True


def determinant(rows):
    """Integer determinant with exact pivoting. Do not modify the input."""
    a = rows
    sign, prev = 1, 1
    while len(a) > 1:
        p = next((k for k, r in enumerate(a) if r[0]), None)
        if p is None:
            return 0
        if p:
            sign *= -1
            a = [a[p], *a[1:p], a[0], *a[p+1:]]
        c = a[0][0]
        a = [[(c*x - y*r[0])//prev for x, y in zip(r[1:], a[0][1:], strict=True)]
             for r in a[1:]]
        prev = c
    return sign*a[0][0]


def block_indices(ids, n, k):
    require(type(ids) is list and len(ids) == k and
            all(type(i) is int and 0 <= i < n for i in ids) and
            ids == sorted(set(ids)), 'block indices must be distinct, increasing, in range')


def bracket(fixed, last, scale, entry):
    """Check a one-grid-step interval for each of the three separate scores."""
    n, d = len(fixed), len(fixed[0])
    k = d if last is None else d-1
    add = [] if last is None else [last]
    require(type(entry) is dict and set(entry) == {'lo', 'witness'}, 'score record')
    lo, ids = entry['lo'], entry['witness']
    require(type(lo) is int and 0 <= lo <= scale, 'lower grid point')
    block_indices(ids, n, k)
    require(not pivot_test([fixed[i] for i in ids]+add, lo+1, scale),
            'upper witness does not work')
    if lo:
        for subset in combinations(fixed, k):
            require(pivot_test([*subset, *add], lo, scale), 'a block violates the lower bound')
    return lo


def prove_tree(rows, t, scale, proof):
    """Read a preorder stream. At a split consume the negative child first."""
    d = len(rows[0])
    blocks = list(combinations(range(len(rows)), d-1))
    def valid(i):
        return type(i) is int and 0 <= i < len(blocks)

    @lru_cache(maxsize=None)
    def fixed_data(i):
        ds = [rows[j] for j in blocks[i]]
        lengths = [dot(r, r) for r in ds]
        multiple = prod(lengths)
        # The determinant is linear in the last row. Compute its
        # coefficients once with fraction-free elimination.
        coeff = [(-1)**(d-1-j)*determinant([r[:j]+r[j+1:] for r in ds])
                 for j in range(d)]
        return ds, multiple, [multiple//l for l in lengths], coeff

    def leaf(terms, path):
        require(type(terms) is list and len(terms), 'empty or malformed leaf')
        total = [0]*d
        bound = 0
        for line in terms:
            require(type(line) is list and len(line) == d+1, 'malformed vector record')
            i, *v = line
            vector(v, d)
            require(valid(i) and i in path, 'uses an unassigned sign')
            ds, mul, weights, coeff = fixed_data(i)
            require(path[i]*dot(coeff, v) > 0, 'wrong side of the null hyperplane')
            a = sum(dot(r, v)**2*w for r, w in zip(ds, weights, strict=True))
            q = t*t*dot(v, v)*mul - scale*scale*a
            require(q > 0, 'test vector outside the open cone')
            bound += isqrt(q//(mul*scale*scale))
            total = [x+y for x, y in zip(total, v, strict=True)]
        require(dot(total, total) <= bound*bound, 'insufficient cancellation')

    require(set(proof) == {'root', 'nodes'}, 'unexpected tree field')
    root, nodes = proof['root'], proof['nodes']
    require(valid(root) and type(nodes) is list, 'root or node stream')
    # Iterative parsing ensures that deep trees do not exhaust recursion.
    path = {root: 1}
    events = [('visit', root)]
    pos = leaves = depth = width = 0
    while events:
        event, i = events.pop()
        if event == 'leave':
            del path[i]
        elif event == 'other':
            path[i] = 1
            events.append(('visit', i))
        else:
            require(pos < len(nodes), 'missing subtree')
            item = nodes[pos]
            pos += 1
            if type(item) is int:
                require(valid(item) and item not in path, 'invalid split')
                path[item] = -1
                events.extend([('leave', item), ('other', item), ('visit', item)])
            else:
                leaf(item, path)
                leaves += 1
                depth = max(depth, len(path))
                width = max(width, len(item))
    require(pos == len(nodes), 'trailing data in tree')
    return dict(leaves=leaves, depth=depth, width=width)


def verify(record):
    expected = {'format', 'fixed', 'initial', 'added', 'scale', 'old', 'before', 'after',
                'goal', 'upper', 'proof'}
    require(type(record) is dict and set(record) == expected and
            record['format'] == 'bw-completion-v1', 'certificate type or fields')
    rows, initial, added = record['fixed'], record['initial'], record['added']
    require(type(rows) is list and rows and type(rows[0]) is list, 'fixed rows')
    d, n = len(rows[0]), len(rows)
    require(d >= 2 and n >= d, 'expected at least d fixed rows')
    for r in rows+[initial, added]:
        vector(r, d)
    scale, t, goal = record['scale'], record['upper'], record['goal']
    require(goal in ('all', 'including'), 'goal')
    require(type(scale) is int and scale > 0 and type(t) is int and 0 < t <= scale+1, 'scale or upper')
    old = bracket(rows, None, scale, record['old'])
    before = bracket(rows, initial, scale, record['before'])
    after = bracket(rows, added, scale, record['after'])
    start, lo = (min(old, before), min(old, after)) if goal == 'all' else (before, after)
    require(t > max(lo, start), 'impossible interval')
    details = {}
    proof = record['proof']
    require(type(proof) is dict, 'proof')
    if proof == {'kind': 'fixed'}:
        require(goal == 'all' and t >= old+1, 'fixed block does not bound this objective')
    elif set(proof) == {'cap'}:
        block_indices(proof['cap'], n, d-1)
        require(not pivot_test([rows[i] for i in proof['cap']], t, scale),
                'unverified interlacing bound')
    else:
        details = prove_tree(rows, t, scale, proof)
    return dict(d=d, n=n, goal=goal, scale=scale, old=old, before=before, after=after,
                start=start, lower=lo, upper=t, **details)


def read(path):
    opener = gzip.open if path.suffix == '.gz' else open
    with opener(path, 'rt', encoding='utf-8') as f:
        return json.load(f)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('certificates', type=Path, nargs='+')
    for path in parser.parse_args().certificates:
        r = verify(read(path))
        sign = '<' if r['lower'] else '<='
        print(path, f"d={r['d']} {r['goal']} {r['lower']}/{r['scale']} {sign} optimum "
                    f"<= {r['upper']}/{r['scale']}  {r.get('leaves', 0)} leaves", flush=True)


if __name__ == '__main__':
    main()
