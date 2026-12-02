"""Check which split odd primes can support a short dependence of orthogonal QPSK columns.

Run with Python 3.10 or later. All arithmetic is integral. Codes for normalized
rows give the base-four phase exponents after a leading entry equal to one.
"""
import argparse
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
import json
from math import gcd, isqrt


def row_phases(code, width):
    return (0,) + tuple((code // 4**k) % 4 for k in range(width - 1))


@lru_cache(None)
def ratios(code, width):
    row = row_phases(code, width)
    return tuple((row[j] - row[k]) % 4 for j,k in combinations(range(width), 2))


def retain_balanced(rows, width):
    while rows:
        supports = [set(column) for column in zip(*(ratios(r,width) for r in rows))]
        kept = tuple(row for row in rows if all((phase+2)%4 in opts
                     for phase,opts in zip(ratios(row,width),supports)))
        if len(kept) == len(rows):
            break
        rows = kept
    return rows


def primitive(row):
    divisor = gcd(*row)
    return tuple(x//divisor for x in row) if divisor else tuple(row)


def reduce_row(vector, basis):
    for pivot, row in sorted(basis.items()):
        if vector[pivot]:
            a, b = row[pivot], vector[pivot]
            vector = primitive([a*x-b*y for x,y in zip(vector,row)])
    return vector


@lru_cache(None)
def contains_gram(rows, width):
    """Does the rational span contain the moment vector of an identity matrix?"""
    units = ((1,0),(0,1),(-1,0),(0,-1))
    basis = {}
    for code in rows:
        v = (1,) + tuple(x for phase in ratios(code,width) for x in units[phase])
        v = reduce_row(v,basis)
        pivot = next((j for j,x in enumerate(v) if x), None)
        if pivot is not None:
            basis[pivot] = v
    target = (1,) + (0,) * (width*(width-1))
    return not any(reduce_row(target,basis))


def cyclic_cosets(p, root):
    orbit = {1,p-1,root,p-root}
    q = (p-1)//4
    for g in range(1,p):
        reps = []
        x = 1
        for j in range(q):
            if j and x in orbit:break
            reps.append(x)
            x = x*g%p
        if len(reps)==q:
            return reps
    raise ValueError('failed to generate multiplicative quotient')


def canonical_tuples(q, width):
    for tail in combinations_with_replacement(range(q),width-1):
        exps = (0,)+tail
        gaps = tuple(b-a for a,b in zip(exps,(*tail,q)))
        if all(gaps <= gaps[j:]+gaps[:j] for j in range(1,width)):
            yield exps


@lru_cache(None)
def all_patterns(width):
    return tuple((e, sum(d*4**j for j,d in enumerate(e)))
                 for e in product(range(4),repeat=width))


def scan(p,width):
    root=next(i for i in range(2,p) if (i*i+1)%p==0)
    powers=(1,root,p-1,p-root)
    reps=cyclic_cosets(p,root)
    split=width//2
    @lru_cache(None)
    def sums(coeffs):
        totals={}
        for pattern,code in all_patterns(len(coeffs)):
            v=sum(c*powers[e] for c,e in zip(coeffs,pattern))%p
            totals.setdefault(v,[]).append(code)
        return totals
    stats=Counter()
    survive=[]
    for exps in canonical_tuples(len(reps),width):
        stats['classes']+=1
        coeff=tuple(reps[e] for e in exps)
        left=sums(coeff[1:1+split])
        right=sums(coeff[1+split:])
        rows=tuple(sorted(lo+4**split*hi for v,lows in left.items()
                          for hi in right.get((-1-v)%p,()) for lo in lows))
        if len(rows)<width:continue
        stats['enough_rows']+=1
        rows=retain_balanced(rows,width)
        if len(rows)<width:continue
        stats['after_balance']+=1
        if contains_gram(rows,width):survive.append(coeff)
    return {**stats,'surviving_coefficients':survive}


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('width',type=int,choices=range(2,6))
    args=cli.parse_args()
    width=args.width
    bound=width**width//2**(width-1)
    report={p:scan(p,width) for p in range(5,bound+1,4)
            if all(p%d for d in range(2,isqrt(p)+1))}
    print(json.dumps({'terms':width,'bound':bound,'primes':report},sort_keys=True,indent=2))


if __name__=='__main__':main()
