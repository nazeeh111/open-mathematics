"""Exact inequalities for rank 13 with one extra form and order 16."""
from itertools import combinations_with_replacement
from math import comb
from pathlib import Path
import json


def kraw(n,i,a):
    return sum((-1)**h * 4**(i-h) * comb(a,h)*comb(n-a,i-h)
               for h in range(i+1))


def rank13():
    # f is nonpositive on the possible nonzero evaluation weights.
    c = [38926787768453200, -12356511955565360, 2351498789524500,
         -772779444642590, 157071575141360, -40542219353020,
         14452248212364, 0, 2199806950800, 601125187040, 371546024920,
         103294796847, 30342073300, 2710712290, 0, 0, 79583504]
    f = [sum(y*kraw(27,i,j) for i,y in enumerate(c)) for j in range(28)]
    if c[5] >= 0 or min(c[6:]) < 0 or max(f[9:27]) > 0:
        raise ValueError("Rank-thirteen signs")
    a = c[0]*5**13-f[0]
    b = -c[5]*5**13
    if a <= 415*b:
        raise ValueError("Rank-thirteen bound")
    print('V[5] >=', a, '/', b)
    return a,b


def order16():
    n = 16
    s = 10**30
    u,v = json.loads(Path(__file__).with_name('split-nine.json').read_text())
    pairs = list(combinations_with_replacement(range(1,n+1),2))
    if (len(u)!=17 or u[0]!=0 or len(v)!=len(pairs)
            or any(type(x) is not int for x in u+v)):
        raise ValueError("Invalid multiplier list")
    B = [comb(n,a)*4**a for a in range(n+1)]
    K = [[kraw(n,i,a) for a in range(n+1)] for i in range(n+1)]
    low = sum(B[i]*u[i] for i in range(1,n+1))
    for (i,j),y in zip(pairs,v):
        low += y*B[i]*B[j]
        if i+j>=5:
            low += min(0,s*int(i+j==5)-5**n*y)*min(B[i],B[j])
    for a,b in pairs:
        if a+b<9 or a==b==n:
            continue
        r = sum(y*(K[i][a]*K[j][b]+int(a!=b)*K[i][b]*K[j][a])
                for (i,j),y in zip(pairs,v)) - u[a] - int(a!=b)*u[b]
        low += min(0,r)*min(B[a],B[b])
    if low <= 119*s:
        raise ValueError("Order-sixteen bound")
    print('V[1,4] + V[2,3] >=',low, '/', s)
    return low,s


if __name__ == '__main__':
    rank13()
    order16()
