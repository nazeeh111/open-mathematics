"""Replay the four TikZ figures and the literal stage table in pallet-polygons.tex.

Run with assertions enabled and width_threshold.py on PYTHONPATH.
No TeX execution or external Python package is needed.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import re
from audit_polygon_layouts import plan, spins, grid_tiles


TEX=Path(__file__).with_name('pallet-polygons.tex').read_text()
PICTURES=re.findall(r'\\begin\{figure\}.*?\\end\{figure\}',TEX,re.S)


def wheel(stats):
    fig=PICTURES[0]
    p=plan(3,1,3)
    assert (p.W,p.H,p.a,p.b,p.count)==(157,63,4,13,190)
    actual=set(grid_tiles(p))
    choices=spins(p,actual)
    assert len(choices)==2
    assert r'\foreach \sign/\pos in {1/0,-1/62}' in fig
    assert r'\foreach \k in {0,1,2}' in fig
    shapes=re.findall(r'\[fill=tile[hv],frame\] \(([^,)]+),([^)]+)\) rectangle \+\+\((\d+),(\d+)\);',fig)
    assert len(shapes)==4
    values={r'4*\k':0,r'13+4*\k':13,'0':0,'12':12}
    def val(key,i):
        return values[key]+(4*i if r'\k' in key else 0)
    starts={(val(x,i),val(y,i),int(w),int(h)) for i in range(3) for x,y,w,h in shapes}
    for fx in (False,True):
        cells=set()
        for x,y,w,h in starts:
            if fx:
                x=25-x-w
            add=set(product(range(x,x+w),range(y,y+h)))
            assert not cells&add
            cells.update(add)
        assert cells==set(product(range(25),repeat=2))-{(12,12)}
        stats['wheel_cells']+=len(cells)
    assert r'(12,12) rectangle (13,13)' in fig
    for mask in range(4):
        data=set(actual)
        for j,(old,new) in enumerate(choices):
            if mask>>j&1:
                data.difference_update(old)
                data.update(new)
        assert len(data)==190
        stats['wheel_choices']+=1


def anchors(stats):
    p=plan(5,2,9)
    assert (p.W,p.H,p.a,p.b,p.count)==(10001,698,11,100,6346)
    A=set(grid_tiles(p))
    assert len(A)==p.count
    H=PICTURES[1]
    assert r'\foreach \k/\y in {0/277,1/288,2/299}' in H
    assert r'\foreach \j in {0,...,3,20,21}' in H and r'\foreach \j in {5,...,9}' in H
    assert r'Advance at \(5000\)' in H
    for y in (277,288,299):
        for j in range(40,62):
            actual=[delta for delta in range(2) if ('H',j*100+delta,y) in A]
            expected=[1] if j<44 or j>=60 else [0] if 45<=j<50 else []
            assert actual==expected
            stats['horizontal_cells']+=1
    V=PICTURES[2]
    assert r'\clip (0,0) rectangle (199,310)' in V
    assert r'(99.5,110.5) circle' in V
    assert r'(100+11*\j,\y) circle' in V and r'\foreach \y in {110,210}' in V
    targets={(4401+11*j,y) for j,y in product(range(9),(132,232))}
    assert all(('V',x,y) in A for x,y in targets)
    stats['high_vertical_anchors']=len(targets)
    counts=Counter()
    for o,x,y in A:
        w,h=(p.a,p.b) if o=='V' else (p.b,p.a)
        if x<4500 and x+w>4301 and y<332 and y+h>22:
            counts[x-4301,y-22,w,h]+=1
    # Read each drawn rectangle, in the actual clipping coordinates.
    coords=re.findall(r'\\filldraw\[frame,fill=\w+\] \(([^,]+),(\d+)\) rectangle \+\+\((\d+),(\d+)\)',V)
    expected=Counter()
    for expr,y,w,h in coords:
        if expr in (r'11*\j',r'1+11*\j',r'100+11*\j'):
            base={r'11*\j':0,r'1+11*\j':1,r'100+11*\j':100}[expr]
            for j in range(9):
                expected[base+11*j,int(y),int(w),int(h)]+=1
        elif expr in ('-10','-1'):
            expected[int(expr),int(y),int(w),int(h)]+=1
        else:
            raise AssertionError(expr)
    assert r'(0,211+11*\j) rectangle ++(100,11)' in V
    assert r'(99,11*\j) rectangle ++(100,11)' in V
    for j in range(9):
        expected[0,211+11*j,100,11]+=1
    for j in range(10):
        expected[99,11*j,100,11]+=1
    assert expected==counts,(expected-counts,counts-expected)
    stats['crop_tiles']=sum(counts.values())
    used=set()
    for x,y,w,h in counts:
        used.update(product(range(max(x,0),min(199,x+w)),range(max(y,0),min(310,y+h))))
    assert set(product(range(199),range(310)))-used=={(99,110)}


def conditional(stats):
    fig=PICTURES[3]
    assert r'0/1/1,12/2/{1/3},24/3/{1/6}' in fig
    assert r'(7,\j) rectangle ++(1,1)' in fig
    assert r'(6,\j) rectangle ++(3,1)' in fig
    assert r'(6,0) rectangle (9,8)' in fig
    for r,s in product(range(8),range(9)):
        for i in (1,2,3):
            hits=[j%18==7 for j in range(72)
                  if (i==3 or j%8==r) and
                     (j%9==s if i==1 else (j%9)//3==s//3)]
            shade=(r%2==1 and s==7) if i==1 else (r%2==1 and s>=6) if i==2 else s>=6
            assert Q(sum(hits),len(hits))==int(shade)*Q(1,(1,3,6)[i-1])
            stats['conditional_cells']+=1

def integer(expr,values):
    """Parse the manuscript's small expression grammar without executing TeX."""
    expr=expr.replace("'",'prime').replace('_0','zero')
    tokens=re.findall('[0-9]+|[A-Za-z](?:prime|zero)?|[()+-]',expr)
    assert ''.join(tokens)==expr
    def total():
        acc=0
        sign=1
        while tokens and tokens[0]!=')':
            if tokens[0] in '+-':
                sign=1 if tokens.pop(0)=='+' else -1
            value=1
            while tokens and tokens[0] not in '+-)':
                token=tokens.pop(0)
                if token=='(':
                    value*=total()
                    assert tokens.pop(0)==')'
                else:
                    value*=int(token) if token.isdigit() else values[token]
            acc+=sign*value
        return acc
    v=total()
    assert not tokens
    return v


def stage(stats):
    table=TEX.split(r'\begin{table}')[1].split(r'\end{table}')[0]
    rows=[]
    for line in table.splitlines():
        if line.startswith(r'\(\HH') or line.startswith(r'\(\VV'):
            orient='H' if line.startswith(r'\(\HH') else 'V'
            fields=line.replace(r'\(','').replace(r'\)','').rstrip('\\').split('&')
            assert len(fields)==5
            phase,iv,base,count=fields[1:]
            assert iv.startswith('[') and iv.endswith(')')
            left,right=iv[1:-1].split(',')
            rows.append((orient,phase,left,right,base,count))
    assert len(rows)==15
    for K,s,e in product((1,2,4,7),(1,3,5),(0,2)):
        d=2*K*s+1+e
        p=plan(2*K+1,s,d)
        H,W,b,a,h=p.H,p.W,p.b,p.a,p.h
        for i in range(1,h):
            v=(i-1)//2
            top=i%2==1
            z,c=divmod(v,K)
            zz,cc=divmod(i-1-v,K)
            pp=K-c
            u=K*s-v
            w=h-i-u
            X=i*(a-1)*b
            Y=(a*i+z)*b
            F=X+(a-1)*b
            L0=(u-1)*a+(pp-1)*b
            vals=dict(i=i,d=d,X=X,Y=Y,Z=Y+b,F=F,u=u,w=w,U=u*a+K*b,
                      Lzero=L0,H=H,W=W,a=a,b=b,p=pp,pprime=K-cc,
                      z=z,c=c,zprime=zz,cprime=cc,K=K)
            found=[]
            for o,*rules in rows:
                phase,left,right,base,count=[integer(expr,vals) for expr in rules]
                tw,th=(b,a) if o=='H' else (a,b)
                x=left+(phase-left)%tw
                y=H-base-th*count if top else base
                cols=max(0,(right-x+tw-1)//tw)
                if cols and count:
                    found.append((x,y,tw,th,cols,count))
                stats['printed_rows']+=1
            reference=[]
            for k in range(20):
                g=p.grid_at(5+20*(i-1)+k)
                if g:
                    reference.append((g.x,g.y,g.w,g.h,g.columns,g.rows))
            assert sorted(found)==sorted(reference)
            stats['stages']+=1


def convex_lift(stats):
    for side in (1,2,3):
        points=list(product(range(side),repeat=2))
        for bits in product((0,1),repeat=len(points)):
            ceiling=2*side**2
            for (x,y),f in zip(points,bits):
                values=[]
                for F in (bits,[0]*len(bits)):
                    bound=min(ceiling-i*i-j*j+v-2*i*(x-i)-2*j*(y-j)
                              for (i,j),v in zip(points,F))
                    values.append(sum(int(0<=t<=bound) for t in range(ceiling+2)))
                assert values[0]-values[1]==f
                stats['lifted_cells']+=1
            stats['binary_arrays']+=1


if __name__=='__main__':
    if not __debug__:
        raise SystemExit("This audit requires assertions. Remove -O.")
    assert len(PICTURES)==4
    stats=Counter()
    wheel(stats)
    anchors(stats)
    conditional(stats)
    print('All four figures checked',dict(stats),flush=True)
    stage(stats)
    convex_lift(stats)
    print('Manuscript checked',dict(stats))
