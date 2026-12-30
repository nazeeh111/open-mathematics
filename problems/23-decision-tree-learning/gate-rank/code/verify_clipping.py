"""Test the clipping identity and a nontrivial common fractional certificate.

Two signed tests share 32 positions. The equal-weight groups have sizes
8, 8 and 16. Each pair of biases is integrated exactly by conditioning
on the choices in the shared group and evaluating beta integrals.
"""
from fractions import Fraction as Q
from itertools import product
from math import comb, prod

from trees import demand
from verify_pair_votes import emit


SIZES = (8, 8, 16)
WEIGHTS = ((Q(1, 2), -Q(1, 4)), (Q(1, 4), Q(1, 2)), (Q(1, 2), -Q(1, 2)))
SHARES = ((1, 0), (0, 1), (Q(1, 2), Q(1, 2)))
BIAS = (-Q(55, 8), Q(23, 8))
POINTS = list(product(*(range(n+1) for n in SIZES)))


def value(x, j):
    return BIAS[j]+sum(k*w[j] for k, w in zip(x, WEIGHTS))


def probability(p, n, k):
    return comb(n, k)*p**k*(1-p)**(n-k)


def mixed(a, b, c):
    # Given j choices of the first bias in the shared group, i of them
    # are ones. Of the remaining 16-j choices, c-i ones use 1-v.
    total = Q(0)
    for j in range(17):
        for i in range(max(0, c-(16-j)), min(c, j)+1):
            other = 16-j-(c-i)
            left = Q(comb(8, a)*comb(j, i), (9+j)*comb(8+j, a+i))
            right = Q(comb(8, b)*comb(16-j, c-i), (25-j)*comb(24-j, b+other))
            total += Q(comb(16, j), 65536)*left*right
    return total


def clip(j, r, scores):
    def g(x):
        return min(1+r, max(-1-r, scores[x]))
    # Differentiate the mass directly at interior points. Check it against
    # the oriented one-coordinate differences in the manuscript.
    rates = (Q(1, 2), 0, Q(1, 4)) if j == 0 else (0, Q(1, 2), -Q(1, 4))
    count = 0
    for s, t in product((Q(-3, 4), Q(0), Q(1, 2)), repeat=2):
        weights = ((1+s)/2, (1+t)/2, (2+s-t)/4)
        pmfs = [[probability(p, n, a) for a in range(n+1)]
                for n, p in zip(SIZES, weights)]
        change = gap = near = Q(0)
        for x in POINTS:
            mass = prod(row[k] for row, k in zip(pmfs, x))
            if abs(scores[x]) < 1:
                near += mass
            for idx, (k, n, p, rate) in enumerate(zip(x, SIZES, weights, rates)):
                if not rate:
                    continue
                change += mass*g(x)*rate*(k/p-(n-k)/(1-p))
                if k < n:
                    adj = x[:idx]+(k+1,)+x[idx+1:]
                    gap += mass*(n-k)/(1-p)*rate*(g(adj)-g(x))
        demand(change == gap >= 4*near, 'clipping or derivative identity')
        count += 1
    return count


def test():
    a = [max(map(abs, row)) for row in WEIGHTS]
    demand(all(sum(row) == 1 for row in SHARES), 'shares')
    demand(all(not b or abs(q) == ai for ai, w, z in zip(a, WEIGHTS, SHARES)
               for q, b in zip(w, z)), 'support')
    load = [sum(n*b[j]*z for n, b, z in zip(SIZES, SHARES, a)) for j in (0, 1)]
    demand(load == [8, 8] and sum(load) == 16, 'common cost')
    law = {x: mixed(*x) for x in POINTS}
    demand(sum(law.values()) == 1, 'mass of integrated law')
    good = set(POINTS)
    for j in (0, 1):
        scores = {x: value(x, j) for x in POINTS}
        demand(all(scores.values()), 'strict signs')
        bad = {x for x, v in scores.items() if abs(v) < 1}
        good -= bad
        r = max(abs(scores[x]) for x in bad)
        error = sum(law[x] for x in bad)
        demand(error <= 2*(1+r)/8 < Q(1, 2), 'margin')
        emit(test=j, radius=str(r), small_margin=str(error),
             derivative_checks=clip(j, r, scores), orbits=len(scores))
    demand(good, 'missing center')
    x = min(good, key=lambda u: (sum(abs(2*k-n) for k,n in zip(u,SIZES)), u))
    minimum = min(sum(abs(p-q)*z for p,q,z in zip(x,y,a)) for y in POINTS
                  if any(value(x,j)*value(y,j) < 0 for j in range(2)))
    demand(minimum >= 1, 'a transcript change escaped the certificate')
    emit(center=x, n=sum(SIZES), cost=sum(int(z) for z in load), words=1 << sum(SIZES),
         protected_mass=str(sum(law[x] for x in good)), min_change=str(minimum))


if __name__ == '__main__':
    test()
