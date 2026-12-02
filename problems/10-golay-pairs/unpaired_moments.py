"""Exact rational dual certificates for aperiodic right-tap gap bounds."""
from itertools import combinations, product
import json
from pathlib import Path

SIGNS = ((1,1), (1,-1), (-1,1), (-1,-1))
# Coordinate triples of each delay in the formal basis r,t,d.
DELAYS = ((0,0,0), (1,0,0), (0,1,0), (0,-1,1), (-1,0,1), (0,0,1))
BASE = {}
FIRST = {}
for a,b in combinations(range(6),2):
    lag = tuple(v-u for u,v in zip(DELAYS[a], DELAYS[b]))
    BASE.setdefault(lag,(a,b))
    FIRST[a,b] = BASE[lag]


def feature(key, sites, phase):
    kind, *args = key
    if kind == 'norm':
        return int(phase <= 6)
    if kind == 'mirror':
        return int(phase == args[0])-int(phase == 12-args[0])
    if kind == 'bridge':
        return int(phase == 2)-int(phase == 4)
    if kind == 'single':
        j, = args
        return sites[j][0]*sites[j][1]-sites[0][0]*sites[0][1]
    if kind == 'golay':
        (a,b), = args
        return sum(u*v for u,v in zip(sites[a],sites[b]))
    assert kind == 'cross'
    (a,b), i,j = args
    u,v = FIRST[a,b]
    return sites[a][i]*sites[b][j] - sites[u][i]*sites[v][j]


def verify(row):
    root,h,ell,scale=(row[k] for k in ('root','h','ell','scale'))
    terms=row['terms']
    assert scale % 5 == 0
    expected = -(scale // 5) * (1 if abs(ell)==2 else 4)
    assert next(v for key,v in terms if key==['norm']) == expected
    weights = (1,2*h,0,-2*root*ell,0,root)
    tested = 0
    for phase in range(1,12):
        active = list(range(phase)) if phase<=6 else list(range(phase-6,6))
        for letters in product(SIGNS,repeat=len(active)):
            sites=[(0,0)]*6
            for k,letter in zip(active,letters):
                sites[k]=letter
            if sum(weights[5-k]*a-root*weights[k]*b for k,(a,b) in enumerate(sites))%5:
                continue
            bound=-scale if phase in (3,9) else 0
            assert sum(v*feature(key,sites,phase) for key,v in terms)<=bound
            tested+=1
    return tested


if __name__=='__main__':
    data=json.loads((Path(__file__).parent/'certificates/right-tap-weights.json').read_text())
    assert {(r['root'],r['h'],r['ell']) for r in data} == set(product((2,3),(-1,1),(-2,-1,1,2)))
    print('Verified',sum(verify(r) for r in data),'signed local inequalities across all 16 cases.')
