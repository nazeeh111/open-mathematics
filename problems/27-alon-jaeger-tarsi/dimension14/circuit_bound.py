"""Exact lower bound on the number of projective five-circuits of a counterexample."""
import json
import sys
from itertools import combinations_with_replacement
from math import comb
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from split_certificate import krawtchouk

N = 14
PAIRS = list(combinations_with_replacement(range(N + 1), 2))
SHELL = [comb(N,i)*4**i for i in range(N + 1)]


def profiles():
    for z in range(N+1):
        for s,t in combinations_with_replacement(range(N-z+1),2):
            rem = N-z-s-t
            if rem < 0:
                continue
            for r in combinations_with_replacement(range(rem+1),4):
                if sum(r) != rem:
                    continue
                ends = [N-z-s,N-z-t]
                mixed = [N-z-v for v in r]
                if min(ends+mixed) > 0:
                    yield (z,s,t,*r), ends, mixed


def verify(data, signatures):
    weights = data['multipliers']
    scale = data['scale']
    if data['n'] != N or type(scale) != int or scale <= 0 or any(type(w) != int for w in weights):
        raise ValueError('Invalid integer certificate')
    constant = {}
    caps = {}
    for side in ('W','V'):
        for i,j in PAIRS:
            key = side,i,j
            if i == 0 or (side == 'W' and (i+j <= 6 or i == j == N)) or (side == 'V' and i+j <= 4):
                constant[key] = int(i == j == 0)
            else:
                caps[key] = min(SHELL[i],SHELL[j])
    shapes = list(profiles())
    for side in ('W','V'):
        for h,ends,mixed in shapes:
            z,s,t,*r = h
            if side == 'W':
                allowed = min(ends) >= 6 and min(mixed) >= 5 and all(
                    w != 5 or (s,t,*sorted(r[:k]+r[k+1:])) in signatures for k,w in enumerate(mixed))
            else:
                allowed = min(ends) >= 4 and min(mixed) >= 3 and N-z >= 5
            caps[side,*h] = comb(N,2) if allowed else 0

    costs = {key:scale if key in [('V',1,4),('V',2,3)] else 0 for key in caps}
    it = iter(weights)
    lower = 0

    def equation(terms, rhs):
        nonlocal lower
        row = {}
        for key,v in terms:
            if key in constant:
                rhs -= v*constant[key]
            else:
                row[key] = row.get(key,0)+v
        if not rhs and not any(row.values()):
            return
        y = next(it)
        lower += y*rhs
        for key,v in row.items():
            costs[key] -= y*v

    def cell(side,i,j):
        return side,min(i,j),max(i,j)

    for side in ('W','V'):
        for i in range(N+1):
            equation([(cell(side,i,j),1) for j in range(N+1)],SHELL[i])
    K = [[krawtchouk(N,i,j) for j in range(N+1)] for i in range(N+1)]
    for i,j in PAIRS:
        equation([(('V',i,j),5**N)] + [(cell('W',a,b),-K[i][a]*K[j][b])
                 for a in range(N+1) for b in range(N+1)],0)
    for side in ('W','V'):
        for j in range(1,N+1):
            for k in (1,2):
                terms = [(cell(side,k,j),-(N-1 if k == 1 else 1))]
                terms.extend(((side,*h),4*(ends if k == 1 else mixed).count(j)) for h,ends,mixed in shapes)
                equation(terms,0)
    if next(it,None) is not None:
        raise ValueError('Unused certificate multiplier')
    lower += sum(min(v,0)*caps[key] for key,v in costs.items())
    if lower != data['lower'] or lower <= 204*scale:
        raise ValueError('Circuit lower bound did not verify')
    return lower,scale


if __name__ == '__main__':
    base = Path(__file__).resolve().parent
    signatures = {tuple(r) for r in json.loads(Path(sys.argv[1]).read_text())}
    data = json.loads((base/'circuit_multipliers.json').read_text())
    lower,scale = verify(data, signatures)
    print(f'2 times the five-circuit count >= {lower}/{scale}; at least 103 circuits')
