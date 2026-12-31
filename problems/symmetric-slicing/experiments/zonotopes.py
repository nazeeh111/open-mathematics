"""Exact integer coefficient search for a stronger zonotope inequality.

With n length variables the coefficient calculation involves polynomials of
degree d(d+2). No cancellation is evaluated in floating-point arithmetic.
The full 72-case test is optional. See audit/experiments.md for the derivation.
"""
from collections import defaultdict
from itertools import combinations
from random import Random
from argparse import ArgumentParser

CASES = ((2,5,25), (3,5,15), (3,6,15), (3,7,8), (4,6,5), (4,7,3), (5,7,1))


def det(rows):
    """Bareiss elimination over the integers, with row swaps."""
    b = [list(row) for row in rows]
    sign = previous = 1
    n = len(rows)
    for i in range(n-1):
        if b[i][i] == 0:
            z = next((k for k in range(i+1,n) if b[k][i]),None)
            if z is None:
                return 0
            b[i], b[z] = b[z], b[i]
            sign *= -1
        for j in range(i+1,n):
            for k in range(i+1,n):
                value = b[i][i]*b[j][k]-b[i][k]*b[j][i]
                q,r = divmod(value,previous)
                if r:
                    raise ArithmeticError("inexact division")
                b[j][k] = q
        previous = b[i][i]
    return sign*b[-1][-1]


def product(p,q,sign=1,output=None):
    if output is None:
        output = defaultdict(int)
    for i,a in p.items():
        if a:
            for j,b in q.items():
                if b:
                    output[i+j] += sign*a*b
    return output


def polynomial_det(moment,d):
    # Dynamic programming over used column sets.
    order = {0:{0:1}}
    for k in range(d):
        nxt = defaultdict(lambda:defaultdict(int))
        for mask,term in order.items():
            for j in range(d):
                if not (mask >> j)&1:
                    sign = (-1)**((mask >> (j+1)).bit_count())
                    product(term,moment[k][j],sign,nxt[mask|(1<<j)])
        order = nxt
    return order[(1<<d)-1]


def polynomials(rows):
    n,d = len(rows),len(rows[0])
    # A generator occurs at most once in a volume monomial, at most
    # three times in a second-moment monomial. No carries in this radix.
    radix = 3*d+4
    ids = [radix**i for i in range(n)]
    volume = {}
    moments = [[defaultdict(int) for _ in range(d)] for _ in range(d)]
    minors = {indices:det([rows[i] for i in indices]) for indices in combinations(range(n),d)}

    def side(B,i):
        # Orientation of the lifted d+1 tuple, appended index last.
        indices = (*B,i)
        for k in sorted(range(d+1),key=lambda k:indices[k],reverse=True):
            rest = indices[:k] + indices[k+1:]
            sign = (-1)**(k+sum(a>b for j,a in enumerate(rest) for b in rest[j+1:]))
            v = sign*minors[tuple(sorted(rest))]
            if v:
                return 1 if v>0 else -1
        raise ArithmeticError("singular basis")

    for B,minor in minors.items():
        if not minor:
            continue
        weight = abs(minor)
        base = sum(ids[i] for i in B)
        volume[base] = weight
        signs = {i:side(B,i) for i in range(n) if i not in B}
        for i in range(n):
            for j in range(n):
                if i in B or j in B:
                    if i != j:
                        continue
                    factor = 1
                else:
                    factor = 3*signs[i]*signs[j]
                tag = base+ids[i]+ids[j]
                for a in range(d):
                    for b in range(d):
                        c = rows[i][a]*rows[j][b]
                        if c:
                            moments[a][b][tag] += weight*factor*c
    if not volume:
        raise ValueError("generators do not span")
    power = {0:1}
    for _ in range(d+2):
        power = product(power,volume)
    return power,polynomial_det(moments,d),ids,radix


def check(rows):
    power,determinant,ids,radix = polynomials(rows)
    if sum(determinant.values()) <= 0:
        raise ArithmeticError("nonpositive integrated determinant")
    positive = zero = 0
    for e in power.keys() | determinant.keys():
        p,q = power.get(e,0),determinant.get(e,0)
        if not p and not q:
            continue
        if p < q:
            raise ArithmeticError((rows,[e//b%radix for b in ids],p,q))
        if p == q:
            zero += 1
        else:
            positive += 1
    return positive,zero


def examples(full):
    rng = Random(8124)
    # A parallelotope and a redundant description of a parallelotope.
    for K in ([[1,0],[0,1]], [[1,1],[2,2],[3,-1],[-6,2]]):
        if check(K)[0]:
            raise ArithmeticError("failed parallelotope control")
    cases = total = zeros = 0
    for d,n,count in CASES:
        take = count if full else (1 if n<=6 and d<=4 else 0)
        for it in range(count):
            rows = [[rng.randint(-5,5) for _ in range(d)] for __ in range(n)]
            if it < take:
                pos,zero = check(rows)
                cases += 1
                total += pos+zero
                zeros += zero
                print(f"d {d} n {n} case {it+1} positive {pos} zero {zero}",flush=True)
    print(f"{cases} families, {total} coefficients in the union of supports, "
          f"{zeros} zero differences, no negative differences")


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--full",action="store_true",help="all 72 test families, can be slow")
    examples(parser.parse_args().full)
