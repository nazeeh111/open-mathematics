"""Decode the exact fractional-cover certificate from fixed-hole-counts.tex.

No numerical optimizer is used. Multiplicities in this check are twice
the fractional weights. The upper bound is proved in the manuscript.
"""
from collections import Counter
from itertools import product
from pathlib import Path
import re


def read_starts():
    source = Path(__file__).with_name('fixed-hole-counts.tex').read_text()
    table = source.split(r'\label{tab:cover}',1)[1].split(r'\end{table}',1)[0]
    rows = re.findall(r'^(\d+)&([A-Za-z-]+)&([A-Za-z-]+)&(\d+)&([A-Za-z-]+)&([A-Za-z-]+)\\',table,re.M)
    assert len(rows)==13
    seen = set()
    tiles = []
    for row in rows:
        for half in (row[:3],row[3:]):
            y = int(half[0])
            assert y not in seen
            seen.add(y)
            for u,v,letters in ((3,2,half[1]),(2,3,half[2])):
                if letters=='-':
                    continue
                assert letters.lower()==''.join(sorted(set(letters.lower())))
                for letter in letters:
                    x = ord(letter.lower())-ord('a')
                    tiles.append((x,y,u,v,1+int(letter.isupper())))
    assert seen==set(range(26))
    assert len(tiles)==182
    return tiles


def family(base,m,n):
    tiles = base.copy()
    W,H = 26+6*m,27+6*n
    for x,y in product(range(26,W,3),range(0,24,2)):
        tiles.append((x,y,3,2,2))
    for x in range(26,W,2):
        tiles.append((x,24,2,3,2))
    for x,y in product(range(0,W-2,3),range(27,H,2)):
        tiles.append((x,y,3,2,2))
    for y in range(27,H,3):
        tiles.append((W-2,y,2,3,2))
    cells = Counter()
    weights = Counter()
    for x,y,u,v,q in tiles:
        assert (u,v) in ((2,3),(3,2)) and q in (1,2)
        assert 0<=x<x+u<=W and 0<=y<y+v<=H
        weights[u]+=q
        for X,Y in product(range(x,x+u),range(y,y+v)):
            cells[X,Y]+=q
    for x,y in product(range(W),range(H)):
        assert cells[x,y]==(0 if 9<=x<17 and 8<=y<17 else 2)
    assert weights[3]==12*((4+m)*(4+n)-3)
    assert weights[3]+weights[2]==(W*H-72)//3
    return weights[3]//2


def connection():
    import fixed_hole as exact
    from row_totals import interval
    row = interval(2,3,[(8,26),(9,18),(10,26)])
    col = interval(3,2,[(9,27),(8,18),(9,27)])
    for profile in (row,col):
        assert (profile.first,profile.last,profile.step)==(12,84,6)
    for m,n in product((0,1,5,2**70+1),repeat=2):
        data = 26+6*m,27+6*n,2,3
        hole = 9,8,8,9
        span = exact.spectrum(*data,hole)
        assert (span.first,span.last,span.step)==(30,6*((4+m)*(4+n)-4),6)
        assert exact.pack(*data,span.last+6,hole) is None
        for k in (span.first,span.last):
            plan = exact.pack(*data,k,hole)
            assert exact.verify(*data,k,plan,hole)
    print('Row and column counts 12 through 84 by 6, 16 family comparisons')


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    base = read_starts()
    assert Counter((u,q) for _,_,u,_,q in base)=={(3,1):100,(3,2):28,(2,1):54}
    for m,n in product(range(5),repeat=2):
        family(base,m,n)
    print('Table decoded, 182 starts, 78 horizontal and 27 vertical by weight')
    print('25 exact double covers checked cell by cell')
    connection()
