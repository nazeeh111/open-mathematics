"""Check the manuscript examples and vector drawings from their source.

Place this beside central-hits.tex and central_hits.py. Run with Python
3.10 or newer, with assertions enabled. No third-party modules required.
"""
from math import gcd
from pathlib import Path
from re import findall, search

from central_hits import bounds, grids26

HERE = Path(__file__).resolve().parent
ARTICLE = (HERE / 'central-hits.tex').read_text()


def small():
    W, H, a, b = 7522, 878, 19, 59
    assert divmod(W*H, a*b) == (5891, 505)
    assert W*H - 5890*a*b == 1626
    raw = findall(r'\\([hv])grid\{(\d+)\}\{(\d+)\}\{(\d+)\}\{(\d+)\}', ARTICLE)
    boxes, used = [], set()
    for symbol, *ends in raw:
        x, y, X, Y = map(int, ends)
        assert 0 <= x < X <= W and 0 <= y < Y <= H
        w, h = (b, a) if symbol == 'h' else (a, b)
        assert (X-x) % w == (Y-y) % h == 0
        assert all(X <= l or x >= r or Y <= low or y >= high
                   for l, low, r, high in used)
        used.add((x, y, X, Y))
        boxes.append((x, y, w, h, (X-x)//w, (Y-y)//h))
    assert len(boxes) == 26 and len(used) == 26
    assert sum(c*r for _, _, _, _, c, r in boxes) == 5890
    assert sorted(boxes) == sorted(grids26(W,H,a,b))
    print('Grid figure matches exactly:', len(boxes), 'boxes, 5890 tiles.')


def labels():
    raw = search(r'\\foreach \\j/\\l/\\r in \{([0-9,/]+)\}',ARTICLE)[1]
    samples = [tuple(map(int,t.split('/'))) for t in raw.split(',')]
    assert len(samples) == 8
    assert [x for x,_,_ in samples] == list(range(8))
    for x, a0, a in samples:
        assert 0 <= a0 <= a <= 5
        if x:
            _, prev0, prev = samples[x-1]
            assert a0 >= prev0 and a >= prev
            assert max(0, a-a0-prev+prev0) <= a-prev <= 4+a-a0
    labels = {(x,p) for x,lo,hi in samples for p in range(lo+1,hi+1)}
    for p in range(1,6):
        occupied = {x for x,l in labels if l == p}
        assert len(occupied) == max(occupied) - min(occupied) + 1
    raw = search(r'\\foreach \\x/\\y in \{([0-9,/]+)\}',ARTICLE)[1]
    marked = {(int(t.split('/')[0]),int(t.split('/')[1])+1) for t in raw.split(',')}
    assert marked == {(x,p) for x,p in labels if p%4 == 1}
    print('Label figure:',len(labels),'units in 5 intervals,',len(marked),'marked cells.')


def cycle():
    raw = search(r'\\foreach \\a/\\b in \{([0-9,/]+)\}',ARTICLE)[1]
    arcs = [tuple(map(int,t.split('/'))) for t in raw.split(',')]
    assert len(arcs) == 4 and all(v-u == 19 for u,v in arcs)
    assert r'\foreach \a in {38,...,49}' in ARTICLE
    assert r'(88,0) rectangle (118,.57)' in ARTICLE
    lifted = sorted(arcs + [(u,u+1) for u in range(38,50)] + [(88,118)])
    assert lifted[0][0] == 0 and lifted[-1][1] == 118
    assert all(lifted[i][1]==lifted[i+1][0] for i in range(len(lifted)-1))
    assert len(set(x%59 for x,_ in lifted)) == len(lifted)
    units = [(x,x-29) for x,X in lifted if X-x==1]
    assert units == [(38+r,9+r) for r in range(12)]
    assert [p for _,p in units[2:10]] == list(range(11,19))
    assert r'\ifnum\r>1\ifnum\r<10' in ARTICLE
    print('Opened cycle:',len(lifted),'edges, 2 turns and 8 distinguished offsets.')


def counts():
    raw = findall(r' (\d+)&(\d+)&(\d+)&(\d+)&(\d+)', ARTICLE.split(r'\begin{example}\label{eight}',1)[1].split(r'\end{example}',1)[0])
    table = [tuple(map(int,s)) for s in raw]
    expected = []
    for u in range(3):
        for v in range(2,6-2*u):
            lam = 5-2*u-v
            expected.append((u,v,lam,(7-u*v)*(8-lam),8*(4-u)))
    assert table == expected and len(table)==6
    assert all(x>y for *_,x,y in table)
    W,H,a,b = 2860598462502,411563,19,27438
    assert gcd(a,b)==1 and divmod(W*H,a*b)==(2258328796833,137400)
    p=bounds(W,H,a,b)
    assert (p.upper,p.Q,p.loss)==(2258328796832,104256814,210+6*b)
    assert W*H - p.upper*a*b == 24*b+210 == 658722
    assert b-30+11==27419 and b-30+18==27426
    print('Six demand/supply rows and large example verified. Optimum',p.upper)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('This audit requires assertions.')
    small()
    labels()
    cycle()
    counts()
