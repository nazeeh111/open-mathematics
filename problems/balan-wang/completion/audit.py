"""Second proof reader for the completion examples. Standard library only.

Use characteristic coefficients of sums of rank-one projectors, cofactor
null vectors, rational quadratic forms and a bottom-up proof traversal.
This module imports no other code from the study.
"""
import argparse
from fractions import Fraction as Q
from functools import lru_cache
import gzip
import itertools
import json
import math
from pathlib import Path


def check(ok, why):
    if not ok:
        raise ValueError(why)


def inner(u, v):
    return sum(a*b for a, b in zip(u, v, strict=True))


def shifted_symmetric_sums(rows, level, scale):
    """Elementary symmetric functions of scaled nonzero slots less the shift.

    For k rows take the d eigenvalues on signal space. After subtracting
    the shift, remove d-k forced copies of minus that shift.
    """
    k, d = len(rows), len(rows[0])
    norms = [inner(v, v) for v in rows]
    z = math.lcm(*norms)
    shift = z*level**2
    a = [[sum(v[i]*v[j]*(z//b) for v, b in zip(rows, norms, strict=True))*scale**2
          - (shift if i == j else 0) for j in range(d)] for i in range(d)]
    # Recurrence E_j = e_j I - A E_{j-1}, e_j = trace(A E_{j-1})/j.
    sums = [1]
    e = [[int(i == j) for j in range(d)] for i in range(d)]
    for t in range(1, d+1):
        p = [[inner(r, c) for c in zip(*e)] for r in a]
        coeff, rem = divmod(sum(p[i][i] for i in range(d)), t)
        check(rem == 0, 'non-integral trace')
        sums.append(coeff)
        e = [[int(i == j)*coeff - p[i][j] for j in range(d)] for i in range(d)]
    # Divide prod(1+lambda x) by the known factors 1-shift*x.
    for _ in range(d-k):
        tmp = [1]
        for b in sums[1:]:
            tmp.append(b+shift*tmp[-1])
        check(tmp.pop() == 0, 'missing forced eigenvalue')
        sums = tmp
    return sums


def above(rows, level, scale):
    # All eigenvalues are real. All coefficients of prod(x+lambda)
    # are positive iff no lambda is nonpositive.
    return all(x > 0 for x in shifted_symmetric_sums(rows, level, scale))


def null_vector(rows):
    """Signed cofactors along the last row, via a subset expansion."""
    d = len(rows)+1
    f = {0: 1}
    for row in rows:
        g = {}
        for mask, coefficient in f.items():
            for j, x in enumerate(row):
                if mask & (1 << j):
                    continue
                sign = (-1)**((mask >> (j+1)).bit_count())
                new = mask | (1 << j)
                g[new] = g.get(new, 0) + sign*coefficient*x
        f = g
    v = [(-1)**(d-1-j)*f[(1 << d)-1-(1 << j)] for j in range(d)]
    check(all(not inner(r, v) for r in rows), 'bad null vector')
    return v


def audit(data):
    check(type(data) is dict and data.get('format') == 'bw-completion-v1', 'format')
    rows = data['fixed']
    n, d = len(rows), len(rows[0])
    check(n >= d >= 2, 'shape')
    def row(v):
        check(type(v) is list and len(v) == d and all(type(x) is int for x in v)
              and any(v), 'direction')
    for r in rows+[data['initial'], data['added']]:
        row(r)
    goal, upper, scale = data['goal'], data['upper'], data['scale']
    check(goal in ('all', 'including') and type(upper) is int and type(scale) is int and
          0 < upper <= scale+1 and scale > 0, 'threshold')
    def score(which, extra):
        lo, w = data[which]['lo'], data[which]['witness']
        k = d-len(extra)
        check(type(lo) is int and lo >= 0, 'level')
        check(type(w) is list and all(type(i) is int for i in w), 'witness')
        found = False
        for ids in itertools.combinations(range(n), k):
            block = [rows[j] for j in ids]+extra
            if lo:
                check(above(block, lo, scale), 'failed block')
            if list(ids) == w:
                found = not above(block, lo+1, scale)
        check(found, 'missing upper witness')
        return lo

    cap = score('old', [])
    start = score('before', [data['initial']])
    end = score('after', [data['added']])
    if goal == 'all':
        start, end = min(start, cap), min(end, cap)
    check(max(start, end) < upper, 'interval')
    tests = list(itertools.combinations(rows, d-1))
    proof = data['proof']
    if proof == {'kind': 'fixed'}:
        check(goal == 'all' and upper > cap, 'unusable fixed cap')
        return end, upper, 0
    if set(proof) == {'cap'}:
        block = proof['cap']
        check(type(block) is list and all(type(i) is int for i in block)
              and tuple(block) in itertools.combinations(range(n), d-1), 'interlacing labels')
        check(not above([rows[i] for i in block], upper, scale), 'interlacing')
        return end, upper, 0

    @lru_cache(maxsize=None)
    def normal(i):
        return null_vector(tests[i])

    @lru_cache(maxsize=None)
    def quadratic(i):
        # Form the column Gram matrix once for each selected row set.
        # Clear all its denominators before evaluating any leaf vectors.
        z = Q(upper, scale)**2
        a = [[z*int(j == k)-sum(Q(r[j]*r[k], inner(r, r)) for r in tests[i])
              for k in range(d)] for j in range(d)]
        den = math.lcm(*(b.denominator for row in a for b in row))
        return den, [[int(b*den) for b in row] for row in a]

    def label(i):
        check(type(i) is int and 0 <= i < len(tests), 'invalid label')
    def add(conditions, idx, sign):
        check(conditions.setdefault(idx, sign) == sign, 'incompatible requirements')

    # A subtree proves its conclusion under the signs actually used at its
    # leaves, excluding those discharged by its internal splits.
    stack = []
    leaves = 0
    for item in reversed(proof['nodes']):
        if type(item) is int:
            label(item)
            check(len(stack) >= 2, 'incomplete tree')
            conditions, used = {}, {item}
            for side in (-1, 1):
                req, internal = stack.pop()
                check(item not in internal and req.pop(item, side) == side, 'invalid split')
                used.update(internal)
                for i, sign in req.items():
                    add(conditions, i, sign)
            stack.append((conditions, used))
            continue
        check(type(item) is list and item, 'no terms')
        leaves += 1
        req = {}
        rhs = 0
        for i, *v in item:
            label(i)
            row(v)
            h = inner(normal(i), v)
            check(h, 'unoriented test')
            add(req, i, 1 if h > 0 else -1)
            den, matrix = quadratic(i)
            q = Q(sum(x*inner(r, v) for x, r in zip(v, matrix, strict=True)), den)
            check(q > 0, 'negative or zero width')
            rhs += math.isqrt(math.floor(q))
        # Independent expansion in pairwise scalar products.
        lhs = sum(inner(a[1:], b[1:]) for a in item for b in item)
        check(rhs**2 >= lhs, 'leaf sum')
        stack.append((req, set()))
    check(len(stack) == 1, 'extraneous subtrees')
    root = proof['root']
    label(root)
    conditions, used = stack.pop()
    check(root not in used and conditions in ({}, {root: 1}), 'undischarged sign')
    return end, upper, leaves


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('inputs', nargs='+', type=Path)
    for file in parser.parse_args().inputs:
        opener = gzip.open if file.suffix == '.gz' else open
        with opener(file, 'rt', encoding='utf-8') as f:
            value = json.load(f)
        lo, hi, leaves = audit(value)
        print(file.name, lo, hi, 'scale', value['scale'], 'leaves', leaves, flush=True)
