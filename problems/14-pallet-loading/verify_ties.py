"""Regression for selected products at a tied area minimum. Standard library only."""
from itertools import product
from pathlib import Path
from subprocess import run
import sys

from return_sweeps import Board,solve

if not __debug__:
    raise SystemExit('Enable assertions for this check.')


def cli(args,expected,success=True):
    path=Path(__file__).with_name('return_sweeps.py')
    p=run([sys.executable,'-B',str(path),*map(str,args)],capture_output=True,text=True)
    if success:
        assert p.returncode==0 and not p.stderr,(args,p)
        assert p.stdout==expected+'\n',(args,p.stdout)
    else:
        assert p.returncode==2 and expected in p.stderr and not p.stdout,(args,p)
    print(' '.join(map(str,args)),expected)


def ring():
    remaining=set(product(range(22),repeat=2))
    C=N=0
    for x,y,w,h in [(0,0,5,4),(10,0,4,5),(12,10,5,4),(0,12,4,5)]:
        nx,ny=(2,3) if w==5 else (3,2)
        for i,j in product(range(nx),range(ny)):
            N+=1
            C+=w==5
            for dx,dy in product(range(w),range(h)):
                remaining.remove((x+i*w+dx,y+j*h+dy))
    assert N==24 and C==12
    assert remaining==set(product((10,11),repeat=2))
    assert {(x%4,y%4) for x,y in remaining}==set(product((2,3),repeat=2))
    assert {(x%5,y%5) for x,y in remaining}==set(product((0,1),repeat=2))
    print('opposite choice',N,'tiles and',C,'of width 5, vacancies',sorted(remaining))


def main():
    dim=(22,22,4,5)
    sg=(1,-1)
    A=Board.make(*dim,sg)
    assert A.tied and (A.S,A.e,A.f,A.g,A.k,A.X,A.Y)==(2,1,-1,-1,1,5,4)
    assert A.X-A.b-A.d*A.w==-2
    assert solve(*dim,signs=sg)==(False,None)
    assert solve(*dim,signs=(-1,-1))==(None,None)
    wide=Board.make(485,1060,21,16,(1,-1),span=2,repeat=2)
    assert (wide.return_width,wide.band_rows)==(10,4)
    # Selecting the other tied products changes the orientation bound.
    assert A.floor==22 and Board.make(*dim,(-1,-1)).floor==12
    ring()
    no='impossible for selected products'
    cli([*dim,'--signs',1,-1],no)
    cli([22,22,5,4,'--signs',1,-1],no)
    cli([*dim,'--signs',-1,-1],'inconclusive')
    cli(dim,'select signs at a tie',False)
    cli([262,268,13,10,'--signs',1,1,'--horizontal',211],no)
    cli([262,268,13,10,'--signs',1,1,'--mixed',0,0,0,0],no)
    cli([1056,4173,31,25],'impossible')
    cli([1056,4173,31,25,'--signs',1,1],'impossible')
    # The one-return reader realizes its asserted subinterval,
    # leaving other tables open when no independent test rejects them.
    for W,H,a,b,S,sg,low,high in [
        (174,170,11,8,6,-1,4,4),
        (262,268,13,10,8,1,4,4),
        (283,442,15,11,8,-1,2,6),
        (1419,1405,29,23,16,-1,4,12)
    ]:
        for u in range(S+1):
            mixed=((u,S-u),(S-u,u))
            ok,L=solve(W,H,a,b,mixed=mixed,signs=(sg,sg))
            if low<=u<=high:assert ok and L.u==u,(u,L)
            else:assert ok is None and L is None
    for S in (4,8,32,2**257):
        a,b=S+7,S+8
        n=S+2
        W,H=a*n+2,b*n-2
        for x,y,u,v,d in [(W,H,a,b,2),(H,W,b,a,2),(W,H,b,a,S),(H,W,a,b,S)]:
            chart=Board.make(x,y,u,v,span=d)
            assert chart.e==chart.f==chart.w==chart.h==1
            assert chart.X==chart.Y==n<min(a,b)
            assert chart.g==chart.k==0 and chart.count==n*n
            if d==S:assert n-(d-1)==3 and d*n>=3*n
    print('PASS')


if __name__=='__main__':
    main()
