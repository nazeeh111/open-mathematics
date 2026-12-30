"""Read the arrays printed in three-units.tex and verify all finite data.

Uses Python 3.10+ with the standard library. Run without -O. This audit
checks finite layouts. The paper proves the infinite families.
"""

from pathlib import Path
from collections import Counter
from itertools import product
import re

SOURCE = Path(__file__).with_name('three-units.tex').read_text()


def read_group(tag):
    body = SOURCE.split('% Begin '+tag+'\n')[1].split('% End '+tag)[0]
    out={}
    key=None
    tile=None
    for raw in body.splitlines():
        if raw.startswith(r'\addlinespace'):
            continue
        name, spec, boxes = raw.split('&')
        if name.strip():
            key=name.strip()
            out[key]=[]
            tile=None
        if spec.strip():
            tile=tuple(map(int,re.findall(r'\d+',spec)))
        assert key and len(tile)==2
        quads=re.findall(r'\((\d+),(\d+),(\d+),(\d+)\)',boxes)
        assert 1<=len(quads)<=3
        out[key].extend([(*map(int,p),*tile) for p in quads])
    return out


def checked(W,H,a,b,boxes):
    counts=Counter()
    tiles=0
    for x,y,w,h,u,v in boxes:
        assert (u,v) in ((a,b),(b,a))
        assert min(w,h)>0 and w%u==h%v==0
        assert 0<=x<=W-w and 0<=y<=H-h
        for i,j in product(range(x,x+w,u),range(y,y+h,v)):
            tiles+=1
            for c,d in product(range(i,i+u),range(j,j+v)):
                counts[c,d]+=1
    return counts,tiles


def fixed(W,H,d,low):
    return Counter({(x,y): d-int((x,y) in low) for x in range(W) for y in range(H)})


def run():
    seed=read_group('Half')
    mid=read_group('Middle')
    last=read_group('Strict')
    assert set(seed)=={'Layer 1','Layer 2','Layer 3'}
    assert set(mid)=={'A','B'} and set(last)=={'C','D'}
    low3={(8,9),(9,9),(9,19),(12,9),(12,29),(13,9)}
    low4={(15,15),(31,20),(39,13),(39,14),(39,21),(39,22),(47,20),(63,15)}
    covered=Counter()
    for name,group in seed.items():
        c,n=checked(22,39,3,5,group)
        assert n==38 and max(c.values())==1
        covered+=c
    assert covered==fixed(22,39,2,low3)
    layers=SOURCE.split('% Begin layers\n')[1].split('% End layers')[0]
    for i,chunk in enumerate(layers.split(r'\node[headline]')[1:],1):
        raw=re.findall(r'\\tiles\{(\d+)\}\{(\d+)\}\{(\d+)\}\{(\d+)\}\{(\d+)\}\{(\d+)\}',chunk)
        data=[(x,y,u*r,v*s,u,v) for x,y,u,v,r,s in (map(int,row) for row in raw)]
        assert sorted(data)==sorted(seed['Layer '+str(i)])
    print('Three opening panels agree with 26 printed grids and six half cells.')
    for k,W,H,holes,N,D,a,b,e in [
        ('A',78,101,{(21,50),(35,35),(42,65)},15,14,5,7,1),
        ('B',74,97,{(39,48),(54,62),(34,69)},14,15,7,5,-1)]:
        c,n=checked(W,H,a,b,mid[k])
        assert c==fixed(W,H,1,holes)
        axes=[set(),set()]
        for x,y,w,h,_,_ in mid[k]+[(x,y,1,1,1,1) for x,y in holes]:
            axes[0].update([x,x+w])
            axes[1].update([y,y+h])
        for vertical,pts in enumerate(axes):
            rep={}
            for z in pts:
                i,j=e*z%a,e*z%b
                t,r=divmod(z-j*N+i*D,a*b)
                assert not r and i<=(1 if vertical else 3) and j<=(3 if vertical else 1)
                rep[z]=(i,j,t)
            for p in holes:
                z=p[vertical]
                i,j,t=rep[z]
                assert rep[z+1]==(i+e,j+e,t)
        print('Board',k,len(mid[k]),'grids',n,'tiles, all labels and vacancy coordinates checked.')
    for k,W,holes,d in [('C',79,low4,2),('D',39,set(),1)]:
        c,n=checked(W,36,5,8,last[k])
        if k=='C':
            assert c==fixed(W,36,d,holes) and n==142
        else:
            assert max(c.values())==1 and n==34
        for x,y,w,h,_,_ in last[k]+[(x,y,1,1,1,1) for x,y in holes]:
            assert (-x)%8<=1 and (-x-w)%8<=1
            assert (-y)%8<=4 and (-y-h)%8<=4
        print('Board',k,len(last[k]),'grids',n,'placements checked.')
    def moved(z): return z+((z+7)//8)*5
    lifted=[(moved(x),moved(y),moved(x+w)-moved(x),moved(y+h)-moved(y),
             13 if u==8 else 5,13 if v==8 else 5) for x,y,w,h,u,v in last['D']]
    c,n=checked(64,61,5,13,lifted)
    assert n==59 and max(c.values())==1
    print('D after lifting to b=13 has exactly 59 ordinary tiles.')


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run without -O to enable the checks.')
    run()
