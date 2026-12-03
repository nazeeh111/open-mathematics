"""Check the conditional subset and projective-line occupancy cuts at order 15.

Run after the split/profile verifier has checked the same table. The sum over
all subsets T of size b is computed by binomial multiplicity, without making
any assumption that individual supports are uniformly distributed.
"""
from fractions import Fraction
from math import comb
from pathlib import Path
import json
import sys


def containing(n, size, weight):
    return comb(n-weight, size-weight) if weight <= size else 0


def check(path):
    n = 15
    data = json.loads(Path(path).read_text())
    if any(Fraction(data['W'][i][j]) for i in range(1, 8) for j in range(1, 8-i)):
        raise ValueError('Primal distance below eight')
    checks = 0
    for side in ('W','V'):
        cells = data[side]
        profiles = data['profiles'][side]
        for b in range(2,n):
            for w in range(4 if side == 'V' else 7,n+1):
                columns = Fraction(cells[1][w])/4
                inside = Fraction(0)
                outside = Fraction(0)
                for z,s,t,*ratios,raw in profiles:
                    amount = Fraction(raw)
                    union = n-z
                    endpoints = [union-s, union-t]
                    multiplicity = endpoints.count(w)
                    if not multiplicity:
                        continue
                    both = containing(n,b,union)
                    inside += amount*multiplicity*both
                    mixed = sum(containing(n,b,union-r) for r in ratios)
                    # On subsets containing both columns every mixed direction
                    # is contained. Otherwise at most one is, counting partners
                    # which are proportional and nonzero outside T.
                    outside += amount*multiplicity*(mixed-4*both)
                    # Also count partners which vanish outside T themselves.
                    for i,weight in enumerate(endpoints):
                        if weight==w:
                            outside += amount*(containing(n,b,endpoints[1-i])-both)
                contained = containing(n,b,w)
                if b >= max(4,w):
                    partners = b-4 if side=='V' or b>=8 else 0
                    if inside > partners*contained*columns:
                        raise ValueError(f'Column occupancy error: {side}, b={b}, w={w}')
                    checks += 1
                if b<n-1:
                    if outside > (b-2)*(comb(n,b)-contained)*columns:
                        raise ValueError(f'Projected line occupancy error: {side}, b={b}, w={w}')
                    checks += 1
    return checks


if __name__=='__main__':
    print('Exact occupancy inequalities passed:',check(sys.argv[1]))
