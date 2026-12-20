"""Exact support bounds. The inputs are multipliers, not code tables.

Use Python 3.11 or newer. All inequalities are checked using integers
or fractions. No solver or third-party package is required.
"""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations_with_replacement
from json import loads
from math import comb
from pathlib import Path

SCALE = 10**46


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def choose(n, r):
    return comb(n, r) if 0 <= r <= n else 0


@cache
def kernel(g, j, h):
    num = sum((-1)**(j-a)*comb(j, a)*choose(g-j, h-a)
              * choose(36-g-j, g-h-j+a) for a in range(j+1))
    return Fraction(num, comb(g, h)*comb(36-g, g-h))


def split(d, row, dual, cost):
    pairs = list(combinations_with_replacement(range(1, 19), 2))
    require((len(row), len(dual)) == (19, 171), 'split multiplier lengths')
    require(row[0] == 0 and all(type(x) is int for x in row+dual), 'split data')
    S = [comb(18, i)*4**i for i in range(19)]
    K = [[sum((-1)**l*4**(i-l)*comb(a, l)*comb(18-a, i-l)
              for l in range(i+1)) for a in range(19)] for i in range(19)]
    low = 4*sum(x*y for x,y in zip(row, S))
    for (i,j),t in zip(pairs, dual):
        low += 4*t*S[i]*S[j]
        if i+j >= 5:
            low += 4*min(SCALE*(i+j == 5)-t*5**18, 0)*min(S[i], S[j])
    for a,b in pairs:
        if not d <= a+b < 36:
            continue
        r = sum(t*(K[i][a]*K[j][b]+(a != b)*K[i][b]*K[j][a])
                for (i,j),t in zip(pairs, dual))-row[a]-(a != b)*row[b]
        r = 4*r+(1+(a != b))*cost[a+b]
        low += min(r, 0)*min(S[a], S[b])
    return low


def packing(g, s):
    # The extra s-g coordinates of a retained pencil through a g-word.
    k = 1
    for i in range(2*s-g-18, -1, -1):
        k = k*(36-g-i)//(s-g-i)
    return k


def charges(d, terms, incidence):
    cost, edge, penalty = Counter(), Counter(), Counter()
    fixed = 2*SCALE*{9:35, 10:57}[d]
    for g,k,t in terms:
        require(all(type(x) is int for x in (g,k,t)), 'integer triple')
        require(d <= g <= 12 and k != 0 and k >= -g and t >= 0, 'triple range')
        if k > 0:
            cost[g] += k*t
            fixed += comb(k+1, 2)*t
            for h in range(g):
                edge[g,h] += t
        else:
            cost[g] -= t
            for h in range(g):
                edge[g,h] += 2*t*kernel(g, -k, h)
    for g,s,t in incidence:
        require(all(type(x) is int for x in (g,s,t)), 'integer incidence price')
        require(d <= g <= 12 and 13 <= s <= 16 and t >= 0, 'incidence range')
        penalty[g,s] += t
        cost[g] -= packing(g, s)*t
    return cost, edge, penalty, fixed


def pencil_charge(d, low, top, edge, penalty):
    maximum = 0
    for g in range(d, 13):
        require(all(edge[g,h] <= 0 for h in range(2*g-top)), 'large support')
    for s in range(low, top+1):
        for zeros in combinations_with_replacement(range(s-d+1), 6):
            if sum(zeros) != s:
                continue
            value = 0
            for g in range(d, 13):
                m = zeros.count(s-g)
                value += edge[g,2*g-s]*comb(m, 2)
                value -= m*sum(penalty[g,u] for u in range(s, 17))
            maximum = max(value, maximum)
    return maximum


def space_charge(d, first, penalty, correction):
    price = Counter()
    for h,j,t in correction:
        require(all(type(x) is int for x in (h,j,t)), 'integer correction')
        require(first <= h <= 17 and 0 <= j <= h-13, 'correction range')
        price[h,j] += t
    maximum = 0
    for h in range(first, 18):
        for line in combinations_with_replacement(range(h-12), 6):
            z = sum(line)
            g = h-z
            if g < d:
                continue
            value = sum(price[h,j]*(6*z-h-5*j) for j in line)
            for s in range(13, 17):
                degree = sum(j >= h-s for j in line)
                value += penalty[g,s]*max(0, degree-1)
            maximum = max(value, maximum)
    return 31*maximum


def replay(r, d, first, expected):
    path = Path(__file__).with_name(f'support{r}-{d}-{first}.json')
    row, dual, terms, incidence, correction = loads(path.read_text())
    cost, edge, penalty, fixed = charges(d, terms, incidence)
    low = split(d, row, dual, cost)
    if r == 2:
        require(first in (13, 14, 15) and not incidence and not correction, 'rank two')
        top = pencil_charge(d, first, 15, edge, penalty)
    else:
        require(r == 3 and first in (14, 15, 16, 17), 'rank three')
        require(pencil_charge(d, 13, 16, edge, penalty) == 0, 'pencil excess')
        top = space_charge(d, first, penalty, correction)
    require(top > 0, 'positive bound')
    result = Fraction(low-4*fixed, 4*top)
    require(expected-1 < result <= expected, 'support comparison')
    print(path.name, 'lower numerator', low, 'offset', fixed, 'maximum', top,
          'required subcodes', expected)


if __name__ == '__main__':
    for d, bounds in [(9, (155004, 690595, 8418366)), (10, (164441, 812845, 5901460))]:
        for i, count in enumerate(bounds):
            replay(2, d, 13+i, count)
    for d, bounds in [(9, (4416, 9520, 19047, 32494)), (10, (7658, 22778, 52703, 168134))]:
        for i, count in enumerate(bounds):
            replay(3, d, 14+i, count)
