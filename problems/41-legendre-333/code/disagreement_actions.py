"""Disagreements fixed by -1 and a subgroup of units.

The short check counts the masks, units and inverse orbits intrinsically
in the binary cyclic algebra. The replay also solves the sign equations.
"""
from functools import cache
from hashlib import sha256
from math import gcd
from pathlib import Path
import json

if not __debug__:
    raise SystemExit('Assertions are required.')

E=Path(__file__).resolve().parents[1]/'evidence'
BOOK='70776f21c3623555c37bd05f90787c7482958abea7d22b55d0e1a8a5b44b6807'
LIMIT=(22,20,20,19,17,17,20,27)
DIV=(3,9,37,111,333)
U=tuple(i for i in range(1,333) if gcd(i,333)==1)


@cache
def extend(H,u):
    x=1
    G=set(H)
    while (x:=x*u%333)not in G:G.update(x*h%333 for h in H)
    return frozenset(G)


def group(i):
    b=(16,16,16,8,8,8,27,31)[i]
    a=(1,4,7,1,4,7,1,1)[i]
    h=next(z for z in U if z%9==a and z%37==b)
    t=extend(frozenset((1,332)),h)
    if i>5:t=extend(t,112)
    assert len(t)==(18,18,18,24,24,24,36,24)[i]
    return t


@cache
def blocks(d,G):
    # Algebra of binary words fixed by G on the characters of order d.
    Gd={a%d for a in G}
    copy=set(Gd)
    k=1
    while pow(2,k,d)not in Gd:
        copy.update(2*a%d for a in list(copy))
        k+=1
    size=len({a%d for a in U})
    assert len(copy)==k*len(Gd) and size%len(copy)==0
    return k,size//len(copy),Gd,copy


@cache
def ordinary(G):
    dim=0
    q=1
    for d in DIV:
        f,m,_,_=blocks(d,G)
        dim+=f*m
        q*=(2**f-1)**m
    return dim,q


@cache
def twisted(G,u):
    count=1
    for d in DIV:
        f,m,A,B=blocks(d,G)
        assert u*u%d in A
        if u%d in A:continue
        if u%d in B:
            assert not f%2
            count*=(2**(f//2)+1)**m
        else:
            assert not m%2
            count*=(2**f-1)**(m//2)
    return count


def expected(i):
    H=group(i)
    total=regular=extra=0
    fixed=2 if i==7 else 0
    assert ordinary(H)[0]==LIMIT[i]+fixed
    for u in U:
        dim,b=ordinary(extend(H,u))
        total+=2**(dim-fixed)
        regular+=b
        extra+=twisted(extend(H,u*u%333),u)
    assert total%216==regular%216==(regular+extra)%432==0
    return [total//216,regular//216,(regular+extra)//432]


def sums(rows):
    cols=list(map(sum,zip(*rows)))
    cols[9]=max(x[9]for x in rows)
    return cols[3:]


def report(part,i):
    assert len(part)==1<<(LIMIT[i]-16)
    for j,row in enumerate(part):
        assert row[:3]==[i,j*65536,(j+1)*65536]
        a,b,c,d,e,r,z,k,t,l=row[3:]
        assert all(v>=0 for v in row)and a==b+c+d+e+r<=65536
        assert r<=k<=r*2**z and k>=t>=l==0
        if r:assert k>=2**z+r-1
    a,b,c,*more=sums(part)
    assert [a,a-b,a-b-c]==expected(i)
    return [a,b,c,*more]


def verify(state=None,subset=None):
    data=(E/'disagreement-actions.json').read_bytes()
    assert sha256(data).hexdigest()==BOOK
    tables=json.loads(data)
    assert len(tables)==8
    paper=E.parent/'paper/disagreement-actions.tex'
    if not paper.exists():paper=E.parent.parent/'disagreement-actions.tex'
    lines=paper.read_text().splitlines()
    for i,t in enumerate(tables):
        v=report(t,i)
        a,b,c,d,e,r,z,k,u,l=v
        row='$'+str(i)+'$&'+'&'.join(map(str,[a,a-b,a-b-c,r,k,u]))
        assert lines.count(row+('\\\\'if i!=7 else ''))==1
        print('Disagreement actions',i,v,flush=True)
        if state is None:continue
        for j,row in enumerate(t):
            if subset is not None and (i,j) not in subset:continue
            output=('task '+' '.join(map(str,row))+'\n').encode()
            for name in ('disagreement_actions','check_disagreement_actions'):
                state.job(f'{name}-{i}-{j}',[state.compile(name),*row[:3]],out=output)


if __name__=='__main__':verify()
