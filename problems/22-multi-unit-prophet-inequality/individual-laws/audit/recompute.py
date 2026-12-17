"""Recompute the ten printed enclosures independently of anc/balanced.py.

Binomial deficits are summed over failures. The rare part instead uses
surplus successes. Work in acceptance probability x, enclose the derivative
zero there, and evaluate x(1-r_x^m) directly by product intervals.
"""
from fractions import Fraction as F
from math import comb, floor, ceil
from pathlib import Path
import re


def excess(n, k, p):
    a, b = p.numerator, p.denominator
    return F(sum((i-k)*comb(n,i)*a**i*(b-a)**(n-i)
                 for i in range(k+1, n+1)), b**n)


def capped(n, k, p):
    return k-excess(n, n-k, 1-p)


def best(m):
    left, right = F(0), F(m-1,m)
    def inc(x):
        a, b = x.numerator, x.denominator
        return (b-a)*((m-1)*(b-a))**m > a**m*((m+1)*b-a)
    for _ in range(96):
        mid = (left+right)/2
        if inc(mid):
            left = mid
        else:
            right = mid
    if not (inc(left) and not inc(right)):
        raise ValueError("derivative did not change sign")
    def factor(x):
        return 1-(x/((m-1)*(1-x)))**m
    return left*factor(right), right*factor(left)


def enclose(n, m, k):
    if k != n-m:
        raise ValueError("wrong capacity")
    s, p, t = F(m-1,m), 1-F(m,3*n), F(1,n**12)
    if not 0 < t < p < s:
        raise ValueError('bad early threshold')
    prophet = capped(n,k,s)+(n-excess(n,k,t)/t)/m
    other = ((m+1)*prophet-k)/m
    last_lo, last_hi = best(m)
    prefix_hi = capped(n-1,k-1,s)+s+F(n,m)
    prefix_lo = prefix_hi-n**2*t
    price = 1+(1-(p/((m-1)*(1-p)))**m)/m**2
    long_hi = (k-1)*(1+F(1,m**2))+F(n+m,m)+last_hi/m**2
    long_lo = capped(n-1,k-1,p)*price+F(n+m,m)+last_lo/m**2-(n+1)**2*t
    if not 0 < prefix_lo <= prefix_hi or not 0 < long_lo <= long_hi:
        raise ArithmeticError('bounds')
    scale = 10**7*n*m**4
    return (floor(scale*(long_lo/other-prefix_hi/prophet)),
            ceil(scale*(long_hi/other-prefix_lo/prophet)))


def main():
    raw = (Path(__file__).resolve().parents[1]/'transport.tex').read_text()
    rows = re.findall(r'^\s*(\d+)\s*&\s*(\d+)\s*&\s*(\d+)\s*&\s*\$(-?\d+)\$\s*&\s*\$(-?\d+)\$', raw, re.M)
    by_size = {}
    for row in rows:
        n,m,k,lo,hi = map(int,row)
        found = enclose(n,m,k)
        if found != (lo,hi) or lo*hi <= 0:
            raise ArithmeticError((n,m,k,found,lo,hi))
        by_size.setdefault(n,[]).append((m,lo>0))
        print('matched',n,m,k,lo,hi,flush=True)
    if len(rows)!=10 or set(by_size)!={64,128,256,512,1024}:
        raise ValueError('row coverage')
    for group in by_size.values():
        m=group[0][0]
        if group != [(m,False),(m+1,True)]:
            raise ValueError('adjacent signs')
    print('All 20 printed endpoints independently reproduced.')


if __name__=='__main__':
    main()
