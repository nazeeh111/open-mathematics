"""Verify an order-fourteen bound from split and two-column profile identities.

Run with Python 3.8 or later and the neighboring cert14-one.json.
No optimizer is used in this replay.
"""
from itertools import combinations_with_replacement
from math import comb
from pathlib import Path
import json
import sys


def kraw(n, i, weight):
    return sum((-1)**j * 4**(i-j) * comb(weight,j) * comb(n-weight,i-j)
               for j in range(max(0, i-n+weight), min(i,weight)+1))


def compositions(total, parts):
    if parts == 1:
        yield (total,)
        return
    for first in range(total+1):
        for tail in compositions(total-first, parts-1):
            yield (first,*tail)


def inventory(h, transpose):
    # Seven coordinate classes are the origin and six projective points of F5^2.
    # Full-support ratios can be assigned in any order since only equality is used.
    points = [(0,0), (1,0), (0,1)] + [(1,r) for r in range(1,5)]
    result = {}
    for i,j in combinations_with_replacement(range(7),2):
        mult = comb(h[i],2) if i == j else h[i]*h[j]
        a,b = points[i]
        c,d = points[j]
        rows = tuple(sorted((bool(a)+bool(b), bool(c)+bool(d))))
        cols = tuple(sorted((bool(a)+bool(c), bool(b)+bool(d))))
        pair = (cols,rows) if transpose else (rows,cols)
        key = (pair, (a*d-b*c)%5 != 0)
        result[key] = result.get(key,0) + mult
    return result


def verify(path, objective="existence"):
    cert = json.loads(Path(path).read_text())
    if objective in ("order16-five", "order16-six"):
        cert = dict(n=16, scale=10**40, multipliers=cert, allowed=[[0,4,0,0,1]])
        n = 16
    elif objective in ("existence", "five", "mixed"):
        n = 14 if objective == "existence" else 15
    else:
        raise ValueError("Unknown objective")
    if cert['n'] != n or cert['allowed'] != [[0,4,0,0,1]]:
        raise ValueError('Unsupported dimension or support restriction')
    scale = cert['scale']
    if type(scale) != int or scale <= 0 or any(type(a) != int for a in cert['multipliers']):
        raise ValueError('Malformed integer multipliers')
    ys = iter(cert['multipliers'])
    shell = [comb(n,i)*4**i for i in range(n+1)]
    pairs = list(combinations_with_replacement(range(n+1),2))
    # Subtract each equation from scaled W[n,n], leaving explicit residual costs.
    coeff = {(k,i,j): 0 for k in (0,1) for i,j in pairs}
    if n == 16:
        for i,j in pairs:
            if i and i+j <= (5 if objective == "order16-five" else 6):
                coeff[1,i,j] = scale * (1 if i==j else 2)
    elif objective == "existence":
        coeff[0,n,n] = scale
    else:
        coeff[1,2,3] = scale
        if objective == "five":
            coeff[1,1,4] = scale
    bound = 0
    for k in (0,1):
        for i in range(n+1):
            y = next(ys)
            bound += y*shell[i]
            for j in range(n+1):
                coeff[k,min(i,j),max(i,j)] -= y
    table = [[kraw(n,i,t) for t in range(n+1)] for i in range(n+1)]
    for i,j in pairs:
        y = next(ys)
        coeff[1,i,j] -= 5**n*y
        for a,b in pairs:
            entry = table[i][a]*table[j][b]
            if a != b:
                entry += table[i][b]*table[j][a]
            coeff[0,a,b] += y*entry
    moments = []
    for k in (0,1):
        end, mixed = [0], [0]
        for w in range(1,n+1):
            y,z = next(ys), next(ys)
            end.append(y)
            mixed.append(z)
            coeff[k,1,w] += (n-1)*y
            coeff[k,min(2,w),max(2,w)] += z
        moments.append((end,mixed))
    shapes = set()
    for z,s,t,*r in compositions(n,7):
        if max((s,t,*r)) < n-z:
            shapes.add((z,*sorted((s,t)),*sorted(r)))
    # The eight keys in lexicographic order agree with the generator's row order.
    keyset = sorted(inventory((1,1,1,1,1,1,1),False))
    trans = {key:next(ys) for key in keyset}
    if next(ys,None) is not None:
        raise ValueError('Extra equation multipliers')
    for k in (0,1):
        end,mixed=moments[k]
        for h in shapes:
            z,s,t,*r = h
            if n == 15 and (min(n-z-s,n-z-t) < (6 if k == 0 else 4) or
                            n-z-max(r) < (5 if k == 0 else 3)):
                continue
            if k == 1 and n-z <= 4:
                continue
            if k == 0 and any(n-z-x == 5 and
                (s,t,*sorted(r[:i]+r[i+1:])) != (0,4,0,0,1)
                for i,x in enumerate(r)):
                continue
            c = -4*(end[n-z-s]+end[n-z-t]+sum(mixed[n-z-x] for x in r))
            inv = inventory(h, k==1)
            c += (1 if k==1 else -1)*sum(y*inv[key] for key,y in trans.items())
            bound += min(0,c)*comb(n,2)
    for (k,i,j),c in coeff.items():
        if i == 0:
            bound += int(j == 0)*c
        elif (k == 0 and (i+j <= (7 if n == 16 else 6) or (n >= 15 and i == j == n))) or (k == 1 and (j <= 2 or (i,j) == (1,3))):
            continue
        else:
            bound += min(0,c)*min(shell[i],shell[j])
    if n == 16:
        threshold = 4 if objective == "order16-five" else 24
        if bound <= threshold*scale:
            raise ValueError("Insufficient order-16 bound")
        print(objective, bound, scale)
        return bound
    if bound != cert['lower'] or bound <= 0:
        raise ValueError(f'Invalid lower numerator {bound}')
    label = {'existence':'W[14,14]', 'five':'V[1,4]+V[2,3]', 'mixed':'V[2,3]'}[objective]
    print(f'{len(shapes)} profiles per orientation, {len(cert["multipliers"])} equations, {label} >= {bound}/{scale}')
    return bound


if __name__ == '__main__':
    if len(sys.argv) not in (3,4):
        raise SystemExit('Usage: python3 verify_cross14.py CERTIFICATE DERIVED_SIGNATURES [existence|five|mixed|order16-five|order16-six]')
    if json.loads(Path(sys.argv[2]).read_text()) != [[0,4,0,0,1]]:
        raise ValueError('Derived signatures do not match the certificate')
    verify(sys.argv[1],sys.argv[3] if len(sys.argv) == 4 else "existence")
