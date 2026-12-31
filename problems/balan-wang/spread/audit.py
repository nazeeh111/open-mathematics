"""Independent replay of the finite experiments. Only standard library imports.

Eliminate the original square matrices, cache their signed determinants and
inverse columns, and check cyclic adjacency by signs of pairs of minors.
"""
from fractions import Fraction
from itertools import combinations
from math import comb, gcd, isqrt, prod
import argparse
import csv
import json
from pathlib import Path


HERE = Path(__file__).resolve().parent
D = 10**10


def must(ok, msg):
    if not ok:
        raise ValueError(msg)


def eliminate(rows, inverse=False, positive=False):
    """Integer elimination, tracking signed pivoted determinants."""
    n = len(rows)
    a = [row[:] for row in rows]
    if inverse:
        for i in range(n):
            a[i].extend(int(i == j) for j in range(n))
    parity = denominator = 1
    for k in range(n):
        if positive:
            if a[k][k] <= 0:
                return False
        elif not a[k][k]:
            r = next((i for i in range(k+1, n) if a[i][k]), None)
            must(r is not None, 'singular matrix')
            parity *= -1
            a[r], a[k] = a[k], a[r]
        pivot = a[k][k]
        for i in range(k+1, n):
            coeff = a[i][k]
            for j in range(k+1, len(a[k])):
                a[i][j], rem = divmod(pivot*a[i][j] - coeff*a[k][j], denominator)
                must(rem == 0, 'elimination')
        denominator = pivot
    if positive:
        return True
    det = parity*denominator
    if not inverse:
        return det
    out = []
    for col in range(n):
        y = [0]*n
        for k in reversed(range(n)):
            y[k], rem = divmod(det*a[k][n+col] -
                       sum(a[k][j]*y[j] for j in range(k+1, n)), a[k][k])
            must(rem == 0, 'back substitution')
        out.append(y)
    return det, out


def scalar(x, y):
    return sum(i*j for i, j in zip(x, y, strict=True))


def compressed(a):
    div = gcd(*a)
    return [i//div for i in a]


def point(n):
    r, s = divmod(n, D)
    return f'{r}.{s:010d}'


def decimal_square(x, up):
    a = isqrt(x.numerator*D**2 // x.denominator)
    return point(a+int(up and a*a*x.denominator != x.numerator*D**2))


def check_row(root, key, stats, limits, spread):
    print('checking', key, flush=True)
    raw = json.loads((root/f'orbits/unit/{key}.json').read_text())
    a = raw['rows']
    n, m = len(a), len(a[0])
    lo = int(limits['floor_1e10'])
    length = [scalar(x, x) for x in a]
    gram = [[scalar(x, y) for y in a] for x in a]
    cache = {}
    sq = {}
    stars = {}
    weak = set()
    certain = tuple(int(i) for i in limits['witness'].split())

    def strong(b, cut):
        mat = [[gram[i][j]*D*D-(length[i]*cut*cut if i == j else 0)
                for i in b] for j in b]
        return eliminate(mat, positive=True)

    for b in combinations(range(n), m):
        det, cols = eliminate([a[i] for i in b], inverse=True)
        cache[b] = (det, cols)
        sq[b] = Fraction(det**2, prod(length[i] for i in b))
        for sub in combinations(b, m-1):
            stars.setdefault(sub, []).append(sq[b])
        must(strong(b, lo), 'lower bound failed')
        if strong(b, 2*(lo+1)):
            continue
        must(not strong(b, 2*lo), 'threshold')
        weak.add(b)
    must(certain in cache and not strong(certain, lo+1), 'upper bound failed')

    record = json.loads((HERE/'records'/f'{key}.json').read_text())
    for field in ('rounded', 'extremes', 'exchange'):
        hi, low = map(tuple, record[field])
        q = sq[hi]/sq[low]
        must(q >= 1 and decimal_square(q, False) == spread[field+'_lo'], 'ratio')
        if field == 'extremes':
            best = max(sq.values())/min(sq.values())
        elif field == 'exchange':
            must(len(set(hi)-set(low)) == 1, 'distinct exchange')
            best = max(max(r)/min(r) for r in stars.values())
        else:
            continue
        label = 'range_hit' if field == 'extremes' else 'exchange_hit'
        must(str(int(best == q)) == spread[label], 'optimum')
    v = [int(s, 16) for s in record['test']]
    intensity = sum(Fraction(scalar(a[i], v)**2, length[i])
                    for i in record['block'])/scalar(v, v)
    must(decimal_square(intensity, True) == spread['ray_hi'], 'ray')
    must(decimal_square(min(intensity, 1/q), True) == spread['omega_hi'], 'upper')

    def sign(h, i, j):
        # Move i and j to the end of the increasing order, then orient.
        b = tuple(sorted(h+(i,j)))
        odd = sum(k > i for k in h) + sum(k > j for k in h) + int(i > j)
        return (cache[b][0] > 0) ^ bool(odd % 2)

    successes = paired = count = mass = 0
    for h in combinations(range(n), m-2):
        count += 1
        rest = [i for i in range(n) if i not in h]
        first = tuple(sorted(h+tuple(rest[:2])))
        duals = cache[first][1]
        u = compressed(duals[first.index(rest[0])])
        r = compressed(duals[first.index(rest[1])])
        v = compressed([scalar(u, u)*i-scalar(u, r)*j for i, j in zip(r, u)])
        must(not scalar(u, v), 'probe orthogonality')
        best = None
        pairs = 0
        found = False
        for i, j in combinations(rest, 2):
            if len({sign(h, i, k) == sign(h, j, k)
                    for k in rest if k != i and k != j}) != 1:
                continue
            pairs += 1
            b = tuple(sorted(h+(i,j)))
            found |= b in weak
            det, cols = cache[b]
            for z in (u, v):
                score = Fraction(det**2*scalar(z, z),
                         sum(length[k]*scalar(z, col)**2 for k, col in zip(b, cols)))
                if best is None or score < best:
                    best = score
        must(pairs == m+1, 'cycle size')
        scaled = D**2*best
        mass += -(-scaled.numerator // scaled.denominator)
        if scaled <= 4*lo**2:
            successes += 1
        else:
            must(scaled > 4*(lo+1)**2, 'roundoff')
        paired += int(found)
    cap = isqrt(mass//count)
    cap += int(cap**2*count < mass)
    miss = Fraction(1)
    for j in range(m+1):
        miss *= Fraction(len(cache)-len(weak)-j, len(cache)-j)
    expected = [len(cache),len(weak),count,successes,paired,
                int((1-miss)*10**6),cap]
    actual = [int(stats[name]) for name in (
        'blocks','weak','cores','probe_hits','pair_hits',
        'uniform_blocks_ppm_floor','probe_rms_1e10_ceiling')]
    must(expected == actual, (key, expected, actual))
    print('passed', key, len(cache), count, flush=True)


def load(file):
    with file.open() as f:
        rows = list(csv.DictReader(f))
    by_name = {r['design']:r for r in rows}
    must(len(by_name) == len(rows), 'unique labels')
    return by_name


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root', type=Path, default=HERE.parent)
    parser.add_argument('--stats', type=Path, default=HERE/'population.csv')
    parser.add_argument('--spread', type=Path, default=HERE/'witnesses.csv')
    parser.add_argument('designs', nargs='*')
    args = parser.parse_args()
    limits, stats, spread = load(HERE/'limits.csv'), load(args.stats), load(args.spread)
    must(set(stats) == set(limits) == {p.stem for p in (args.root/'orbits/unit').glob('*.json')},
         'incomplete reference set')
    for key in args.designs or limits:
        check_row(args.root, key, stats[key], limits[key], spread[key])
