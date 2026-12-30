"""Check printed numbers against the finite witnesses. Run audit.py for the counts."""
from fractions import Fraction as Q
from itertools import combinations
import csv
import json
from math import comb
from pathlib import Path
import re

import core
import large
from proof import determinant, endpoint, norm2, require, verify

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent


def get(design):
    base = ROOT/'orbits/unit'/f'{design}.json'
    if not base.exists():
        tag = {'free-8':'m8-refined','free-9':'m9','free-10':'m10'}[design]
        base = ROOT/f'certificates/frames/{tag}.json'
    return json.loads(base.read_text())


def close_to(value, printed):
    digits = len(printed.split('.')[1])
    radius = Q(1, 2*10**digits)
    t = Q(printed)
    require((t-radius)**2 < value < (t+radius)**2, 'rounded square root '+printed)


def figures():
    src = get('free-4')
    a = src['rows']
    all_pairs = {}
    for score, ids, _, _ in core.trials(a, (0,1)):
        pair = ids[-2:]
        all_pairs[pair] = min(all_pairs.get(pair, score), score)
    pairs = [(4,6),(6,3),(3,5),(5,2),(2,4)]
    require(set(all_pairs) == set(pairs), 'circular order')
    for pair, shown in zip(pairs, ['0.2067','0.6258','0.1874','0.2537','0.5724']):
        close_to(all_pairs[pair], shown)
    summary = verify(src, core.solve(a, (0,1)))
    require(summary['probe'] < Q('0.187398')**2 and
            summary['ray'] < Q('0.184591')**2, 'worked example')

    # Independently enumerate the 210 completions in the second figure.
    a = get('random-7')['rows']
    marked = {1,3,5,9,12}
    totals = [[] for _ in range(6)]
    for six in combinations(sorted(set(range(13))-{2,7,11}), 6):
        r = [a[i] for i in (*six, 2)]
        volume = Q(determinant(r)**2)
        for v in r:
            volume /= norm2(v)
        totals[len(marked.intersection(six))].append(volume)
    require(list(map(len, totals)) == [0,5,50,100,50,5], 'class sizes')
    means = [sum(v)/len(v) for v in totals[1:]]
    for v, shown in zip(means, ['1.00','3.49','8.96','19.42','36.32']):
        close_to(v/means[0], shown)

    # Symmetric conference matrix on a five-cycle with an extra vertex.
    c = [[(0 if i == j else 1 if 5 in (i,j) or (i-j)%5 in (1,4) else -1)
          for i in range(6)] for j in range(6)]
    for i, r in enumerate(c):
        for j, t in enumerate(c):
            require(sum(x*y for x,y in zip(r,t)) == 5*(i == j), 'conference matrix')
    # The two final probabilities are (5 +/- sqrt(5))/20.
    require(2236**2 < 5*10**6 < 2237**2, 'conference probability rounding')
    print('Checked the five pairs, 210 completions and six-row projection.')


def table():
    source = ROOT/'spread.tex'
    if not source.is_file() and ROOT.name == 'anc':
        source = ROOT.parent/'spread.tex'
    article = source.read_text().split(r'\label{tab:separate}')[1]
    table = article.split(r'\end{tabular}')[0].replace(r'\,','')
    rows = re.findall(r'\\texttt\{([a-z]+-\d+)\}\s*&\s*([\d.]+)\s*&\s*([\d.]+)'
                      r'\s*&\s*([\d.]+)\s*&\s*([\d.]+)', table)
    require(len(rows) == 8, 'printed rows')
    for key, *vals in rows:
        rec = json.loads((HERE/f'records/{key}.json').read_text())
        result = verify(get(key), rec)
        for field, val in zip(['rounded','extremes','exchange','omega_upper'], vals):
            digits = len(val.split('.')[1])
            require(endpoint(result[field], digits, field == 'omega_upper') == val,
                    'outward table rounding '+key+' '+field)
    print('Checked all 32 outward endpoints in the volume comparison.')


def counts():
    rows = list(csv.DictReader((HERE/'population.csv').read_text().splitlines()))
    for key, total in [('blocks',8281),('cores',6128)]:
        require(sum(int(row[key]) for row in rows) == total, key)
    seven = {r['design']:(int(r['probe_hits']),int(r['pair_hits']),
                          int(r['uniform_blocks_ppm_floor'])) for r in rows
             if r['design'].endswith('-7')}
    require(seven == {'free-7':(1287,1287,750742), 'paley-7':(1287,1287,750742),
                      'random-7':(21,21,4662), 'fourier-7':(346,403,168311)}, 'hits')
    data = list(csv.DictReader((HERE/'witnesses.csv').read_text().splitlines()))
    for name, total in [('range_hit',4),('exchange_hit',5)]:
        require(sum(int(r[name] or 0) for r in data) == total, name)
    limits = {r['design']:int(r['floor_1e10']) for r in
              csv.DictReader((HERE/'limits.csv').read_text().splitlines())}
    u,v = limits['free-7'], limits['random-7']
    require((u,v) == (540810013,170803) and
            3166*(v+1) < u and u+1 < 3167*v and v*v > 3*10**8,
            'small noise minimax ratio')
    print('Checked the count summaries and minimax comparison.')


def stress():
    rows = list(csv.DictReader((HERE/'large.csv').read_text().splitlines()))
    require([int(r['m']) for r in rows] == [16,32,64], 'stress sizes')
    for r in rows:
        m = int(r['m'])
        require(int(r['all_blocks']) == comb(2*m-1, m)
                and int(r['trials']) == 3 and int(r['pair_visits']) == 3*(m+1),
                'stress counts')
    require([Q(r['omega_hi']) for r in rows] ==
            [Q('2.29268e-9'),Q('1.387955e-8'),Q('6.7315e-10')], 'stress table')
    folder = HERE/'stress'
    src = json.loads((folder/'power-64.json').read_text())
    rec = json.loads((folder/'power-64-92511-0.json').read_text())
    require(src == large.source(64) and rec['core'] == list(core.sample(src['rows'],92511,0)),
            'large design or labels')
    require(endpoint(verify(src, rec)['ray'], 14, True) == rows[-1]['omega_hi'],
            'large witness')
    print('Checked the stress counts and the dimension-64 witness.')


if __name__ == '__main__':
    figures()
    table()
    counts()
    stress()
