"""Examine the cyclic neighbors of a fixed or randomly chosen (m-2)-set.

Two probes per pair, all computed with integers. The score is an upper
bound on the worst-block minimum singular value. Input must be full spark
with n=2m-1. Use proof.py to recheck the reported pair and signal.
"""
import argparse
from fractions import Fraction
from functools import reduce
import json
from math import gcd
from pathlib import Path
from random import Random, SystemRandom

from storage import publish, uncommitted
from separate import adjugate, check, dot, fingerprint, gram, input_rows, partner, primitive


def dual(rows):
    """Return d and columns v_j satisfying rows v_j = d e_j."""
    d, adj = adjugate(gram(rows, [1]*len(rows)))
    vectors = [[dot(row, col) for col in adj] for row in rows]
    g = reduce(gcd, (gcd(*v) for v in vectors), d)
    return d//g, [[x//g for x in v] for v in vectors]


def direction(c):
    # Projective angular order in any nonsingular coordinates on the plane.
    x, y = c[-2:]
    check(x or y, 'zero projection')
    return (0, Fraction(y, x)) if x else (1, Fraction())


def chart(a, core):
    m = len(a[0])
    check(len(a) == 2*m-1 and len(core) == m-2 and
          tuple(sorted(set(core))) == tuple(core) and
          all(type(i) is int and 0 <= i < len(a) for i in core), 'core labels')
    outside = [i for i in range(len(a)) if i not in core]
    d, duals = dual([a[i] for i in [*core, *outside[:2]]])
    coordinates = {i: [dot(a[i], v) for v in duals] for i in outside}
    cycle = sorted(outside, key=lambda i: direction(coordinates[i]))
    u, w = duals[-2:]
    scale, projection = dot(u, u), dot(u, w)
    v = primitive([scale*y - projection*x for x, y in zip(u, w)])
    return d, duals, (u, v), coordinates, cycle


def trials(a, core, mode='unit'):
    """Yield squared reciprocal probe strengths and their data.

    The inverse transpose on each pair is obtained in the same chart.
    The 'coeff' vector is proportional to the data for the solve on the
    unscaled rows, in the order (*core, i, j).
    """
    d, basis, probes, coords, cycle = chart(a, core)
    weights = [dot(row, row) for row in a]
    if mode == 'raw':
        weights = [max(weights)]*len(a)
    check(mode in ('unit', 'raw'), 'unknown scaling')
    for u in probes:
        inner = [dot(u, b) for b in basis]
        for i, j in zip(cycle, cycle[1:]+cycle[:1]):
            c, e = coords[i], coords[j]
            delta = c[-2]*e[-1] - c[-1]*e[-2]
            check(delta, 'coincident lines')
            left = e[-1]*inner[-2] - e[-2]*inner[-1]
            right = c[-2]*inner[-1] - c[-1]*inner[-2]
            # These are d*delta times the inverse-transpose coefficients
            # for the original unnormalized integer rows.
            coeff = [delta*t - x*left - y*right
                     for t, x, y in zip(inner[:-2], c[:-2], e[:-2])]
            coeff.extend([d*left, d*right])
            labels = (*core, i, j)
            rhs = [weights[k]*t for k, t in zip(labels, coeff)]
            value = Fraction((d*delta)**2 * dot(u, u), dot(coeff, rhs))
            yield value, labels, rhs, u


def best(a, core, mode='unit'):
    value, labels, rhs, u = min(trials(a, core, mode), key=lambda t: t[0])
    _, columns = dual([a[i] for i in labels])
    x = primitive([dot(rhs, row) for row in zip(*columns)])
    return value, sorted(labels), x, u


def solve(a, core, mode='unit'):
    value, block, x, u = best(a, core, mode)
    y = partner(a, block, x)
    return {'format':'angular-1', 'rows_sha256':fingerprint(a), 'scale':mode,
            'core':list(core), 'block':block, 'test':list(map(hex, x)),
            'probe':list(map(hex, u)), 'partner':list(map(hex, y))}


def sample(a, seed, index):
    # No explicit seed uses the system generator. Fixed seeds are for replay.
    rng = SystemRandom() if seed is None else Random(f'angular/{seed}/{index}')
    return tuple(sorted(rng.sample(range(len(a)), len(a[0])-2)))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('source', type=Path)
    ap.add_argument('output', type=Path, help='new or existing checkpoint directory')
    ap.add_argument('--scale', choices=['unit', 'raw'], default='unit')
    ap.add_argument('--seed', type=int, help='deterministic comparison seed')
    ap.add_argument('--core', type=int, nargs='*', help='fixed increasing zero-based labels')
    ap.add_argument('--count', type=int, default=1)
    opt = ap.parse_args()
    check(opt.count > 0, 'positive count')
    check(opt.core is None or (opt.count == 1 and opt.seed is None),
          'fixed core requires one trial and no seed')
    src = json.loads(opt.source.read_text())
    a = input_rows(src)
    check(len(a) == 2*len(a[0])-1, 'need n=2m-1')
    import proof
    run = {'format':'angular-run-1', 'rows_sha256':fingerprint(a), 'scale':opt.scale,
           'seed':opt.seed, 'core':opt.core}
    opt.output.mkdir(parents=True, exist_ok=True)
    settings = opt.output/'settings.json'
    if settings.exists():
        check(json.loads(settings.read_text()) == run, 'different run settings')
    else:
        check(all(uncommitted(item) for item in opt.output.iterdir()),
              'directory contains other files')
        write(settings, run)
    winner = None
    for j in range(opt.count):
        path = opt.output/f'trial-{j:06d}.json'
        if path.exists():
            rec = json.loads(path.read_text())
            check(type(rec) is dict and rec.get('format') == 'angular-1', 'trial format')
            want = (opt.core if opt.core is not None else list(sample(a, opt.seed, j))
                    if opt.seed is not None else rec['core'])
            check(rec['core'] == want and rec == solve(a, tuple(want), opt.scale),
                  'damaged trial')
        else:
            h = tuple(opt.core) if opt.core is not None else sample(a, opt.seed, j)
            rec = solve(a, h, opt.scale)
        score = proof.verify(src, rec, opt.scale)['ray']
        if not path.exists():
            write(path, rec)
        else:
            check(json.loads(path.read_text()) == rec, 'concurrent trial mismatch')
        winner = min(winner, (score, path)) if winner else (score, path)
        print(j, 'omega <=', proof.endpoint(score, 12, True), flush=True)
    print('best', winner[1])


def write(path, rec):
    publish(path, json.dumps(rec, indent=2, sort_keys=True)+'\n')


if __name__ == '__main__':
    main()
