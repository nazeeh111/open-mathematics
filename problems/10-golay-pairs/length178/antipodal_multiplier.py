"""Generate all first agreement folds consistent with an invariant raw-row fold."""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from folded_lift import parity_pairs
from golay_support import product
from signs_mod8 import classify


def permute(word, p, unit):
    return sum(((word >> j) & 1) << (unit*j % p) for j in range(p))


def rotate(word, p, b):
    b %= p
    return ((word << b) | (word >> (p-b))) & ((1 << p)-1)


def cyclic_product(a,b,p):
    value = product(a,b)
    return (value & ((1 << p)-1)) ^ (value >> p)


def solutions(columns,target):
    pivots, dependencies = {}, []
    for j,col in enumerate(columns):
        assignment = 1 << j
        while col and col.bit_length() in pivots:
            v,w = pivots[col.bit_length()]
            col ^= v
            assignment ^= w
        if col:
            pivots[col.bit_length()] = col,assignment
        else:
            dependencies.append(assignment)
    assignment = 0
    while target:
        if target.bit_length() not in pivots:
            return
        v,w = pivots[target.bit_length()]
        target ^= v
        assignment ^= w
    yield assignment
    for j in range(1, 1 << len(dependencies)):
        assignment ^= dependencies[(j & -j).bit_length()-1]
        yield assignment


def center_folds(p,h):
    c = (p-1)//2
    groups = []
    seen = set()
    for first in range(p):
        if first in seen:
            continue
        orbit = {first}
        j = h*first % p
        while j != first:
            orbit.add(j)
            j = h*j % p
        seen.update(orbit)
        groups.append(sum(1 << k for k in orbit))
    basis = [(1 << j) | (1 << (p-j)) for j in range(1,c+1)]
    squares = [permute(e,p,2) for e in basis]
    for center in (0,1):
        # Coordinates are shifted so ordinary reflection acts by j -> -j.
        pivots = {}
        for orbit in groups:
            shifted = rotate(orbit,p,center)
            column = shifted ^ permute(shifted,p,-1)
            while column and column.bit_length() in pivots:
                column ^= pivots[column.bit_length()]
            if column:
                pivots[column.bit_length()] = column
        span = list(pivots.values())
        local = set()
        coeff = 0
        for mask in range(1 << len(span)):
            if mask:
                coeff ^= span[(mask & -mask).bit_length()-1]
            cols = [permute_bit ^ rotate(coeff,p,j) ^ rotate(coeff,p,-j)
                    for j,permute_bit in enumerate(squares,1)]
            # X has constant coefficient 1 and equal opposite coefficients.
            for assignment in solutions(cols,coeff):
                x = 1
                for j,e in enumerate(basis):
                    if assignment >> j & 1:
                        x ^= e
                assert cyclic_product(x,x^coeff,p) == 1
                local.add(x)
        yield center, 1 << len(span), local


def agreement_folds(p,h):
    all_folds = set()
    details = []
    c = (p-1)//2
    for center, count, local in center_folds(p,h):
        expand = [1] if center==0 else range(1,p)
        for x in local:
            all_folds.update(rotate(permute(x,p,k),p,c) for k in expand)
        details.append([center,count,len(local)])
    return sorted(all_folds),details


def run(p,h):
    folds,counts=agreement_folds(p,h)
    outcomes = Counter()
    survivors=[]
    for fold in folds:
        for s,t in parity_pairs(p,fold):
            status,_=classify(2*p,s,t,20)
            outcomes[status]+=1
            survivors.append([hex(s),hex(t),status])
    return dict(p=p,generator=h,center_counts=counts,folds=len(folds),
                sign_status=dict(outcomes),ordinary_survivors=survivors)


if __name__ == '__main__':
    cli=ArgumentParser(description=__doc__)
    cli.add_argument('--orbit-bases', type=int, choices=(89,101,113),
                     help='emit dephased roots at centers zero and one for the native checker')
    args=cli.parse_args()
    if args.orbit_bases:
        p=args.orbit_bases
        h={89:2,101:87,113:49}[p]
        for center,count,masks in center_folds(p,h):
            for x in sorted(masks):
                print(center,format(x,'x'))
    else:
        print(json.dumps(run(89,2)),flush=True)
