"""Test nonzero specializations of quadratic predictors by polynomial gcd."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product


def trim(f):
    while f and not f[-1]:
        f.pop()
    return f


def gcd(a,b):
    a,b = list(map(Fraction,a)),list(map(Fraction,b))
    while b:
        while len(a)>=len(b):
            scale,shift = a[-1]/b[-1],len(a)-len(b)
            for i,x in enumerate(b):
                a[shift+i] -= scale*x
            trim(a)
        a,b = b,a
    return [x/a[-1] for x in a] if a else []


def residual_gcd(curve):
    # curve[degree][slot][axis][coordinate] consists of Python integers.
    common = []
    for i,j,k in product(range(16),repeat=3):
        coeff = [0]*4
        for d,e,f in product(range(3),repeat=3):
            n = d+e+f
            if n >= 3:
                coeff[n-3] += sum(a[0][i]*b[1][j]*c[2][k]
                                  for a,b,c in zip(curve[d],curve[e],curve[f]))
        common = gcd(common,trim(coeff))
        if common==[1]:
            break
    return common


def test_rays(base, first, second, denom):
    # Multiply all factors by denom; this preserves the identity against
    # the equally scaled target. The order-two coefficients then are integral.
    pairs = list(combinations_with_replacement(range(10),2))
    rays = [{i:1} for i in range(10)]
    rays += [{i:1,j:s} for i,j in combinations(range(10),2) for s in (-1,1)]
    counts = Counter()
    for weights in rays:
        h = sum(first[i]*x for i,x in weights.items())
        q = sum(second[index]*weights[i]*weights[j] for index,(i,j) in enumerate(pairs)
                if i in weights and j in weights)
        curve = [(base*denom).tolist(),(h*denom).reshape(48,3,16).tolist(),
                 q.reshape(48,3,16).tolist()]
        poly = residual_gcd(curve)
        counts[tuple(poly)] += 1
        if poly != [1] and not all(x==0 for x in poly[:-1]):
            print('Possible exact specialization',weights,poly)
    print('Residual gcds after dividing by t^3:',dict(counts))
