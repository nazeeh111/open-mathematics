"""Verify full spark and the score on a prescribed block list. Standard library only."""
import argparse
from fractions import Fraction
import json
from math import isqrt
from pathlib import Path


def require(ok, why):
    if not ok:
        raise ValueError(why)


def passes(rows, cap, cut):
    """Test strict positivity of XX^T - cap*cut^2*I by symmetric elimination."""
    a = [[sum(x*y for x,y in zip(r,s)) - (cap*cut**2 if i == j else 0)
          for j,s in enumerate(rows)] for i,r in enumerate(rows)]
    while a:
        pivot = a[0][0]
        if pivot <= 0:
            return False
        a = [[a[i][j]-Fraction(a[i][0]*a[0][j],pivot)
              for j in range(1,len(a))] for i in range(1,len(a))]
    return True


def sine_upper(s, r):
    """Independent upper bisection using Im (sqrt(1-x²)+ix)^(2s).

    Write a+i sqrt(1-x²) b for a power of the squared base. Only
    the sign of b is needed, on the interval with one interior zero.
    """
    if s == 1:
        return Fraction(1)
    high, low = Fraction(2,s), Fraction(0)
    for _ in range((16*r-1).bit_length()):
        x = (low+high)/2
        t, a, b = 1-x*x, Fraction(1), Fraction(0)
        for _ in range(s):
            a, b = a*(2*t-1)-2*t*x*b, 2*x*a+(2*t-1)*b
        if b > 0:
            low = x
        else:
            high = x
    require(high-low <= Fraction(1,8*s*r), 'sine precision')
    return high


def verify(job, rec, resolution=0):
    require(type(job) is dict and set(job)=={'n','m','blocks'}, 'request')
    n,m,sets = job['n'],job['m'],job['blocks']
    require(type(n) is type(m) is int and n>m>=2, 'size')
    require(type(sets) is list and sets, 'empty list')
    for b in sets:
        require(type(b) is list and len(b) == m and
                all(type(i) is int and 0 <= i < n for i in b) and
                b == sorted(set(b)), 'invalid block')
    require(len(set(map(tuple,sets))) == len(sets), 'repeated test')
    require(type(rec) is dict and set(rec) == {'format','prime','rows','interval','resolution'}
            and rec['format'] == 'list-design-1', 'format')
    a, prime, bracket = rec['rows'], rec['prime'], rec['interval']
    r, s = rec['resolution'], len(sets)
    require(type(r) is int and (r == 0 or r >= 2) and r == resolution, 'resolution')
    height = 32*n*n*s*r if r else 128*n*n*s
    require(type(prime) is int and n <= prime < 2*n and
            all(prime%i for i in range(2,isqrt(prime)+1)), 'prime')
    require(type(a) is list and len(a) == n, 'row count')
    for i,row in enumerate(a):
        require(type(row) is list and len(row) == m and all(
            type(t) is int and abs(t) <= height and t % prime == pow(i,j,prime) for j,t in enumerate(row)),
            'Vandermonde residues')
    require(type(bracket) is list and len(bracket)==3 and
            all(type(t) is int for t in bracket), 'interval')
    l,h,d = bracket
    require(0 <= l < h <= d and h-l == 1 and d==10**10, 'precision')
    cap = max(sum(v*v for v in row) for row in a)
    target = sine_upper(s,r)*Fraction(r-1,r) if r else Fraction(1,16*s)
    bound = max(Fraction(l,d), target)
    upper = False
    for b in sets:
        rows = [a[i] for i in b]
        require(passes(rows,cap,bound),
                'lower guarantee')
        if not upper and not passes(rows,cap,Fraction(h,d)):
            upper = True
    require(upper, 'upper guarantee')
    return Fraction(l,d), Fraction(h,d)


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('request',type=Path)
    ap.add_argument('result',type=Path)
    ap.add_argument('--resolution', type=int, default=0)
    opt = ap.parse_args()
    job, rec = [json.loads(f.read_text()) for f in (opt.request,opt.result)]
    lo,hi = verify(job,rec,opt.resolution)
    print('full spark and raw-cap score on',len(job['blocks']),'specified blocks in',
          f'({lo}, {hi}]')
