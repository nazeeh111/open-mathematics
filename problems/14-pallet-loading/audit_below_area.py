"""Bounded arithmetic checks and direct cell replay for below-area.tex."""
from collections import Counter
from itertools import product
from math import gcd
from pathlib import Path
import re

from below_area import Consecutive, Reader, certificate, dimensions, verify


def physical(W, H, a, b, layout):
    """Mark each physical cell, checking orientation, containment and collisions."""
    rows = [0]*H
    for i in range(layout.count):
        x, y, w, h = layout.tile(i)
        assert (w, h) in ((a, b), (b, a))
        assert 0 <= x and x+w <= W and 0 <= y and y+h <= H
        mask = ((1 << w)-1) << x
        for j in range(y, y+h):
            assert not rows[j] & mask
            rows[j] |= mask
    assert sum(r.bit_count() for r in rows) == layout.count*a*b
    for index in (-1, layout.count, True):
        try:
            layout.tile(index)
        except IndexError:
            continue
        raise AssertionError("out-of-range tile accepted")


def nine():
    cases = Counter()
    count = tiles = cell_boards = endpoints = 0
    samples = [(1,1), (1,2), (3,1), (2,3), (0,0), (1,0), (0,2)]
    for a in range(2, 20):
        for b in range(2, 21):
            if gcd(a,b) != 1:
                continue
            for t in range(1, min(a,b)):
                for sign_a, sign_b in product((-1, 1), repeat=2):
                    for p,q in samples:
                        W,H,_,_ = fields = dimensions(a,b,t,p,q,sign_a,sign_b)
                        # Independent counts of the representations of both walls.
                        assert sum((W-b*j) % a == 0 for j in range(W//b+1)) == p+1
                        assert sum((H-a*j) % b == 0 for j in range(H//a+1)) == q+1
                        assert (W-sign_a)%a == (H-t*sign_a)%a == 0
                        assert (W-t*sign_b)%b == (H-sign_b)%b == 0
                        assert W*H%(a*b)==t
                        grids = certificate(*fields)
                        if grids is None:
                            assert p*q == 0 and (sign_a,sign_b) != (1,1)
                            continue
                        layout = Reader(*fields, grids)
                        assert layout.waste==a*b+t and layout.count==W*H//(a*b)-1
                        assert verify(*fields, layout.count, grids)
                        assert not verify(*fields, layout.count+1, grids)
                        cases[len(grids)] += 1
                        count += 1
                        endpoints += t==min(a,b)-1
                        if max(a,b)<=7 and (p,q) in ((1,1), (1,0), (0,0)):
                            physical(*fields, layout)
                            cell_boards += 1
                            tiles += layout.count
    print('physical grid checks',count,'including',endpoints,'endpoint inputs')
    print('number of grids',dict(sorted(cases.items())))
    print('cell replay',cell_boards,'boards',tiles,'tiles')


def scaling():
    checked = 0
    for a,b,t,p,q in [(5,7,2,1,1),(4,5,2,1,1),(10,7,2,1,1),
                      (9,11,6,3,2),(7,9,5,1,4),(7,10,6,3,1)]:
        for s,d in product((-1,1), repeat=2):
            W,H,_,_=dimensions(a,b,t,p,q,s,d)
            for A,B in [(W,H),(H,W)]:
                for u,v in [(a,b),(b,a)]:
                    fields=3*A+2,3*B+1,3*u,3*v
                    g=certificate(*fields)
                    n=W*H//(a*b)-1
                    assert verify(*fields,n,g)
                    physical(*fields, Reader(*fields,g))
                    checked+=1
    print('scaled boards with both axis and tile orders',checked)
    for s,d in product((-1,1),repeat=2):
        a=2**1024+1
        fields=dimensions(a,a+1,a-1,2**2000+1,2**1500+3,s,d)
        n=fields[0]*fields[1]//(a*(a+1))-1
        layout=Reader(*fields,certificate(*fields))
        assert layout.count==n
        for i in [0,n//2,n-1]:
            x,y,w,h=layout.tile(i)
            assert min(x,y)>=0 and x+w<=fields[0] and y+h<=fields[1]
    print('large binary tests',4)


def consecutive():
    boards = tiles = extended = 0
    for a in range(3,16):
        for t in range(1,a-1):
            for q in range(a+1):
                if t*(q+1)>a-2 and (a-2)%t:
                    continue
                c=Consecutive(a,t,q)
                W,H=c.width,c.height
                n=W*H//(a*(a+1))
                assert W==a*(a+t)-1 and H==(q+1)*a*(a+1)+a-t*(a+1)
                if c.exact:
                    assert c.count == (W//a)*(H//a) == n-(a-1-t*(q+1))
                else:
                    assert c.count == n-1
                    extended += 1
                physical(W,H,a,a+1,c)
                boards += 1
                tiles += c.count
    print('consecutive cell replay',boards,'boards',tiles,'tiles,',extended,'period extensions')


def failures():
    fields=54,83,5,7
    g=certificate(*fields)
    assert len(g)==9
    bad=[(),g[:1]*2,g+g[:1],list(g),g[0],None]
    for i,v in enumerate((-1,0.5,False,1,0,-3)):
        item=list(g[0])
        item[i]=v
        bad.append((tuple(item),)+g[1:])
    bad.extend([((1,0,7,5,8,1),),((0,0,7,5,1,18),)])
    assert all(not verify(*fields,1,h) for h in bad)
    assert all(not verify(*fields,k,g) for k in (True,0,-1,1.0))
    print('rejected malformed plans and requests',len(bad)+4)


def figures():
    src=Path(__file__).with_name('below-area.tex').read_text()
    tests = re.findall(r'% BOARD (\d+) (\d+) (\d+) (\d+) (\d+)\n(.*?)% END BOARD', src, re.S)
    assert len(tests) >= 3
    for W,H,a,b,n,block in tests:
        fields=tuple(map(int,(W,H,a,b)))
        data=tuple(tuple(map(int,t)) for t in re.findall(
            r'\\tiles\{(\d+)\}\{(\d+)\}\{(\d+)\}\{(\d+)\}\{(\d+)\}\{(\d+)\}',block))
        assert data==certificate(*fields)
        layout=Reader(*fields,data)
        assert layout.count==int(n)
        physical(*fields,layout)
    print('figure layouts exactly matched',len(tests))


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('run with assertions enabled')
    failures()
    nine()
    scaling()
    consecutive()
    figures()
