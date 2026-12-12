"""Replay the chart-free preprint, including all previous bounds used there."""
from itertools import combinations_with_replacement
from pathlib import Path
from math import comb
import json
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / 'small-covers'))
sys.path.insert(0, str(ROOT / 'dimension14'))
from ten_cover import equations
from verify_cross14 import inventory, compositions, kraw


def data(path):
    return json.loads((ROOT / path).read_text())


def multipliers(values):
    if not all(type(v) is int for v in values):
        raise ValueError("integer multipliers required")
    return iter(values)


def short(t, r):
    # No private-witness bounds. At t=11 use total weights, at t=12 a 12+13 split.
    if t == 11:
        cert = data('small-covers/circuit11.json')
        y, scale = cert['multipliers'], 10**30
    else:
        y, scale = data('small-covers/short-six.json')[str(r)], 10**32
    rows, rhs, bounds, full = equations(t, r)
    if len(rows) != len(y):
        raise ValueError('row count')
    y = list(multipliers(y))
    low = sum(u*v for u,v in zip(y,rhs))
    for k,(col,(a,b),target) in enumerate(zip(zip(*rows),bounds,full)):
        if target:
            a=b=0
        if t == 11:
            use = k == 24+5
        else:
            side, index = divmod(k, 13*14)
            i,j = divmod(index,14)
            use = side == 1 and 5 <= i+j <= 6
        c = scale*int(use)-sum(u*v for u,v in zip(y,col))
        low += min(c*a,c*b)
    if low <= (234 if t == 11 else 171)*scale:
        raise ValueError('short relation bound')
    print("short", t, r, low, scale)


def graph(n, goal, path):
    # Same equation order as the archived arrays. All support tests use
    # distances 8 and 5, plus the six-in-rank-four exclusion. No chart inputs.
    obj = data(path)
    if n == 16:
        scale, y = 10**40, multipliers(obj)
    else:
        scale, y = obj['scale'], multipliers(obj['y' if n == 13 else 'multipliers'])
    if type(scale) != int or scale <= 0:
        raise ValueError('scale')
    pairs = list(combinations_with_replacement(range(n+1),2))
    shell = [comb(n,i)*4**i for i in range(n+1)]
    c = {(k,i,j):0 for k in (0,1) for i,j in pairs}
    if n <= 14:
        c[0,n,n] = scale
    elif n == 15:
        c[1,2,3] = scale
        if goal == 'five':
            c[1,1,4] = scale
    else:
        for i,j in pairs:
            if i and i+j <= goal:
                c[1,i,j] = scale*(1 if i==j else 2)
    low = 0
    for k in (0,1):
        for i in range(n+1):
            v = next(y)
            low += v*shell[i]
            for j in range(n+1):
                c[k,min(i,j),max(i,j)] -= v
    K = [[kraw(n,i,a) for a in range(n+1)] for i in range(n+1)]
    for i,j in pairs:
        v = next(y)
        c[1,i,j] -= v*5**n
        for a,b in pairs:
            c[0,a,b] += v*(K[i][a]*K[j][b] + (a!=b)*K[i][b]*K[j][a])
    costs = {}
    for k in (0,1):
        for j in range(1,n+1):
            u,v = next(y),next(y)
            costs[k,j] = (u,v)
            c[k,1,j] += (n-1)*u
            c[k,min(2,j),max(2,j)] += v
    inv = {key:next(y) for key in sorted(inventory((1,)*7,False))} if n>=14 else {}
    if next(y,None) is not None:
        raise ValueError('unused multiplier')
    for (k,i,j),value in c.items():
        if i == 0:
            low += value*int(j==0)
        elif i+j >= (5 if k else 8) and not (n>=15 and k==0 and i==j==n):
            low += min(0,value)*min(shell[i],shell[j])
    for h in compositions(n,7):
        z,s,t,*r = h
        if s>t or r!=sorted(r):
            continue
        ends = n-z-s,n-z-t
        mix = [n-z-x for x in r]
        for k,d in enumerate((8,5)):
            if min(ends)+1 < d or min(mix)+2 < d or (k and n-z<5):
                continue
            v = -4*(sum(costs[k,j][0] for j in ends)+sum(costs[k,j][1] for j in mix))
            if inv:
                counts = inventory(h,bool(k))
                v += (2*k-1)*sum(counts[key]*u for key,u in inv.items())
            low += min(0,v)*comb(n,2)
    threshold = {13:62797,14:34269,15:107 if goal=='five' else 85,16:6 if goal==5 else 24}[n]
    if low <= threshold*scale:
        raise ValueError((n,goal,low,scale))
    print('graph', n, goal, low, scale)


if __name__ == '__main__':
    for f in ('split_certificate.py','small-covers/ten_cover.py','small-covers/check_terminal.py',
              'small-covers/arc.py','small-covers/check_distance.py','small-covers/audit_distance.py'):
        subprocess.run([sys.executable, str(ROOT/f)],check=True)
    short(11,0)
    for r in range(5,14):
        short(12,r)
    graph(13,'full','dimension13/n13.json')
    graph(14,'full','dimension14/cert14-one.json')
    for name in ('five','mixed'):
        graph(15,name,f'dimension15/n15-{name}.json')
    for k in (5,6):
        graph(16,k,f'dimension16/n16-8-{k}.json')
