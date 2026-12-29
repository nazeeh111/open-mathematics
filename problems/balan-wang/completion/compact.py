"""Reduce the size of a completed sign tree with independent final checks.

The scale and the claimed interval never change. Each terminal list can be
rescaled on its own. Roundings that lose the proof are discarded.
"""
import argparse
from functools import lru_cache
import gzip
from itertools import combinations
import json
from math import isqrt, lcm
from pathlib import Path
from tempfile import NamedTemporaryFile

from audit import audit, null_vector
from verify import read, dot, require, verify


def compact(source):
    tree = source['proof']
    require('nodes' in tree, 'supply a binary certificate')
    rows = source['fixed']
    d = len(rows[0])
    subsets = list(combinations(rows, d-1))
    scale, t = source['scale'], source['upper']

    @lru_cache(maxsize=None)
    def data(i):
        block = subsets[i]
        norms = [dot(v, v) for v in block]
        k = lcm(*norms)
        return block, k, [k//a for a in norms], null_vector(block)

    def attempt(terms, divider):
        out = []
        total = [0]*d
        width = 0
        for i, *v in terms:
            block, k, weights, u = data(i)
            test = [(x+divider//2)//divider for x in v]
            if not any(test):
                continue
            mag = sum(w*dot(r, test)**2 for w, r in zip(weights, block, strict=True))
            val = t*t*k*dot(test, test)-scale*scale*mag
            if val <= 0 or dot(u, v)*dot(u, test) <= 0:
                return None
            width += isqrt(val//(k*scale*scale))
            total = [a+b for a, b in zip(total, test, strict=True)]
            out.append([i, *test])
        if out and dot(total, total) <= width*width:
            return out
        return None

    def shorten(item):
        if type(item) is int:
            return item
        maxval = max(abs(v) for line in item for v in line[1:])
        divisor = max(1, maxval//10000)
        while divisor > 1:
            result = attempt(item, divisor)
            if result is not None:
                return result
            divisor //= 100
        return item

    result = {**source, 'proof': {'root': tree['root'],
                                'nodes': [shorten(item) for item in tree['nodes']]}}
    check = verify(result)
    require(audit(result) == (check['lower'], check['upper'], check['leaves']), 'audit mismatch')
    return result


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('input', type=Path)
    p.add_argument('output', type=Path, help='new .json.gz file')
    a = p.parse_args()
    require(not a.output.exists() and a.output.name.endswith('.json.gz'), 'choose a fresh .json.gz')
    source = read(a.input)
    before = verify(source)
    print('Original verified', before, flush=True)
    result = compact(source)
    require(verify(result)['upper'] == before['upper'], 'threshold changed')
    blob = json.dumps(result, separators=(',', ':')).encode('ascii')
    with NamedTemporaryFile(dir=a.output.parent, delete=False) as out:
        tmp = Path(out.name)
        out.write(gzip.compress(blob, mtime=0))
    tmp.replace(a.output)
    require(read(a.output) == result, 'write-back')
    print('Rechecked', a.output, 'bytes', a.output.stat().st_size)


if __name__ == '__main__':
    main()
