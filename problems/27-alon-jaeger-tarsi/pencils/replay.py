"""Integer checks for small two-dimensional supports at order eighteen."""
from itertools import combinations_with_replacement
from math import comb
from pathlib import Path
from collections import Counter
import json


def shell(w):
    return comb(18,w)*4**w


def kraw(i,a):
    return sum((-1)**j * 4**(i-j) * comb(a,j) * comb(18-a,i-j)
               for j in range(i+1))


def cap(g):
    h = 1
    for j in range(2*g-16, -1, -1):
        h = (36-j)*h//(g-j)
    return h


def bound(d):
    scale = 10**40
    u, v, triples = json.loads(Path(__file__).with_name(f'pencil{d}.json').read_text())
    pairs = list(combinations_with_replacement(range(1,19),2))
    assert (len(u),len(v)) == (19,171)
    assert all(type(t) is int for t in u+v) and u[0] == 0
    cost, charge = Counter(), Counter()
    base = 2*scale*(35 if d == 9 else 57)
    for g,r,t in triples:
        assert all(type(x) is int for x in (g,r,t))
        assert d <= g <= 12 and r >= 1 and t >= 0
        cost[g] += r*t
        charge[g] += t
        base += comb(r+1,2)*cap(g)*t
    K = [[kraw(i,a) for a in range(19)] for i in range(19)]
    # Multiply by 4 to clear the projective counts.
    total = 4*sum(t*shell(i) for i,t in enumerate(u))
    for (i,j), t in zip(pairs, v):
        total += 4*t*shell(i)*shell(j)
        if i+j >= 5:
            r = int(i+j == 5)*scale - t*5**18
            total += 4*min(r,0)*min(shell(i),shell(j))
    for a,b in pairs:
        if a+b < d or a == b == 18:
            continue
        r = sum(t*(K[i][a]*K[j][b]+(a != b)*K[i][b]*K[j][a])
                for (i,j), t in zip(pairs,v)) - u[a] - (a != b)*u[b]
        r = 4*r + (1+(a != b))*cost.get(a+b,0)
        total += min(r,0)*min(shell(a),shell(b))
    if d == 11:
        assert not triples
        print('Distance at least 11, numerator',total)
        assert total > 4*210*scale
        return total,base,0
    high = 0
    for support in (13,14,15):
        for sizes in combinations_with_replacement(range(support-d+1),6):
            if sum(sizes) != support:
                continue
            # Keep even the two six-fold directions excluded by geometry.
            t = sum(c*comb(sizes.count(support-g),2) for g,c in charge.items())
            high = max(high,t)
    count = (total - 4*base + 4*high-1)//(4*high)
    print('Distance at least',d,'numerator',total)
    print('Base',base,'charge',high,'pencils at least',count)
    assert total > 4*(base+(7553 if d == 9 else 7621)*high)
    return total,base,high


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    for d in (9,10,11):
        bound(d)
