"""Rank cost of regrouping products with the same projected right form."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from project import basis,load,dot,matrices,perp
from pencil import direction
from slack import oriented


def spaces(ts,h,family_dimension=1):
    penalty = 0
    v,_ = matrices(ts,5)
    projected = perp((h,),5)
    groups = defaultdict(list)
    for r,rows in enumerate(v):
        b = [dot(row,e) for row in rows for e in projected]
        norm = direction(b)
        if norm:
            groups[norm].append((r,next(x for x in b if x)))
    result = []
    for g in groups.values():
        # Coefficient row space of the grouped slice before correcting outputs.
        nullity = len(g)-len(basis(ts[r][0] for r,_ in g))
        if not nullity or family_dimension>1:
            penalty += nullity
            result.append(basis(ts[r][2] for r,_ in g))
            continue
        a = [[sum(scale*ts[r][0][i]*ts[r][2][j] for r,scale in g)
              for j in range(20)] for i in range(16)]
        result.append(basis(a))
    return result,penalty


def reduce2(space):
    # A rational RREF might have even denominators. Produce a lattice basis
    # with independent reductions, by choosing a pivot of minimum 2-valuation.
    def valuation(x):
        a,b = abs(x.numerator),x.denominator
        return (a&-a).bit_length()-(b&-b).bit_length()
    rows=[list(row) for row in space]
    for k in range(len(rows)):
        i,j=min(((i,j) for i in range(k,len(rows)) for j,x in enumerate(rows[i]) if x),
                key=lambda ij:valuation(rows[ij[0]][ij[1]]))
        rows[k],rows[i]=rows[i],rows[k]
        pivot=rows[k][j]
        rows[k]=[x/pivot for x in rows[k]]
        for l in range(k+1,len(rows)):
            q=rows[l][j]
            rows[l]=[a-q*b for a,b in zip(rows[l],rows[k])]
    assert all(x.denominator%2 for row in rows for x in row)
    return [sum((int(x.numerator)%2)<<i for i,x in enumerate(row)) for row in rows]


def encode(ts,h):
    groups,penalty=spaces(ts,h)
    print(len(groups),penalty)
    for group in groups:
        evaluated = [[sum(h[k]*w[4*k+j] for k in range(5)) for j in range(4)] for w in group]
        print(len(group),len(basis(evaluated)),*reduce2(group))


if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser()
    p.add_argument('seed',type=Path);p.add_argument('--side',type=int,default=0)
    p.add_argument('--line',nargs=5,type=Q,required=True)
    args=p.parse_args()
    encode(oriented(load(args.seed),args.side),args.line)
