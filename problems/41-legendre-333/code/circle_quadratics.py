"""Degree-two character signs on the order-333 circle.

Recount the coefficients and all five root histograms by Burnside's
lemma. Compare independently normalized sign enumerations, and support
resumable execution with the exact input to each program.
"""
from argparse import ArgumentParser
from collections import Counter
from functools import cache
from hashlib import sha256
from itertools import product
from math import comb
from pathlib import Path
import json
import subprocess

from circle import E, points, plus, minus, mul
from cosines import table

if not __debug__:
    raise SystemExit('Enable assertions.')

N=333
Q=1331
PROGRAMS=('circle_quadratics','check_circle_quadratics')
BOOK=E/'circle-quadratics.json'


@cache
def burnside():
    # Fix d distinct positions, count polynomials vanishing there
    # by Vandermonde rank, remove those with zero highest coefficient,
    # and divide by the free action of scale and rotation.
    h=[0]*5
    for d in range(4,-1,-1):
        s=comb(N,d)*(Q**(5-d)-Q**max(3-d,0))
        count,r=divmod(s,N*(Q-1))
        assert not r
        h[d]=count-sum(comb(j,d)*h[j] for j in range(d+1,5))
        assert h[d]>=0
    assert sum(h)==4*Q**3
    P=points()
    rows=[(*P[i],*P[2*i%N]) for i in range(N)]
    assert len(rows)==N
    def fixed(j):
        # For each choice of a,b, tabulate the constant terms
        # that produce roots. The signs of the gauges are immaterial.
        counts=Counter()
        if j%2:
            v=range(11 if j==1 else Q)
            options=[(v,(0,),v,0),((0,),v,(0,),1)]
        else:
            v=range(11)
            options=[(v,v,v,s) for s in range(4)]
        for A,B,C,k in options:
            for a,b in product(A,B):
                roots=Counter()
                for u,v,x,y in rows:
                    c=(x if k==0 else y if k==1 else plus(x,y) if k==2 else minus(x,y))
                    z=minus(minus(minus(0,c),mul(a,u)),mul(b,v))
                    if z in C:roots[z]+=1
                counts[0]+=len(C)-len(roots)
                counts.update(roots.values())
        assert max(counts)<=4
        return [counts[i] for i in range(5)]
    f,g,l=(fixed(j) for j in (1,2,3))
    assert (sum(f),sum(g),sum(l))==(121+11,4*1331,Q*Q+Q)
    ans=[]
    for v,u,w,z in zip(h,f,g,l):
        n,r=divmod(v+2*u+2*w+z,6)
        assert r==0
        ans.append(n)
    assert sum(ans)==1572262428
    return h,f,g,l,ans


def intervals(alternate):
    # Preserve short test intervals within the full search.
    small=[(i,i+4) for i in (0,580090,1181649)] if alternate else [
           (i,i+2) for i in (0,181000,500000,820000)]
    out=[]
    k=0
    for a,b in small+[(1181653,1181653)]:
        while k<a:
            t=min(k+4096,a)
            out.append((k,t))
            k=t
        if b>a:out.append((a,b))
        k=b
    return out


def totals(rows,alternate):
    assert [(a,b) for a,b,*_ in rows]==intervals(alternate)
    for i,j,*s in rows:
        assert len(s)==9 and all(type(x) is int and x>=0 for x in s)
        assert s[0]==sum(s[1:6])<=Q*(j-i) and s[-1]==0
        assert s[-3]>=s[-2] and s[-3]<=sum(c*2**k for k,c in enumerate(s[1:6]))
    return list(map(sum,zip(*(r[2:] for r in rows))))


def cosines():
    data=(E/'cosines.txt').read_bytes().strip()+b'\n'
    assert list(map(int,data.split()))==[25846028,*table()]
    return data


def verify():
    rows=json.loads(BOOK.read_bytes())
    assert len(rows)==2
    v,w=[totals(r,s) for s,r in enumerate(rows)]
    assert v==w and v[1:6]==burnside()[-1]
    cosines()
    print('Quadratic character sign counts',v)
    return rows


def run(exe,folder,rows,sample):
    data=cosines()
    signature=sha256(exe.read_bytes()+data+bytes([sample])).hexdigest()
    name='quadratic-'+signature
    book=folder/(name+'.jsonl')
    done=set()
    def accept(i,line):
        assert 0<=i<len(rows) and i not in done
        expected='range '+' '.join(map(str,rows[i]))
        assert line==expected
        done.add(i)
    if book.exists():
        for b in book.read_bytes().splitlines(keepends=True):
            assert b.endswith(b'\n')
            i,s=json.loads(b)
            accept(i,s)
    todo=[i for i,(a,b,*_) in enumerate(rows) if (not sample or b-a<=4) and i not in done]
    if not todo:return
    args=[exe,'test'] if sample else [exe]
    with book.open('a') as fp,(folder/(name+'.log')).open('ab') as log,subprocess.Popen(
            args,stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=log,text=True) as p:
        p.stdin.write(data.decode())
        p.stdin.flush()
        assert p.stdout.readline().split()==['catalogue','1181653']
        for i in todo:
            a,b=rows[i][:2]
            p.stdin.write(f'{a} {b}\n')
            p.stdin.flush()
            s=p.stdout.readline().strip()
            if s.startswith('hit '):
                path=folder/(name+'-candidate.txt')
                path.write_text(s+'\n')
                raise RuntimeError(f'Unexpected first word in {path}')
            accept(i,s)
            fp.write(json.dumps([i,s])+'\n')
            fp.flush()
            if len(done)%20==0:print(exe.name,len(done),flush=True)
        p.stdin.close()
        assert not p.stdout.read() and p.wait()==0


def replay(state,sample=False):
    rows=verify()
    for key,r in zip(PROGRAMS,rows):
        run(state.compile(key),state.folder,r,sample)
    print('Matched both samples' if sample else 'Matched both searches')


if __name__=='__main__':
    ap=ArgumentParser(description=__doc__)
    ap.add_argument('--cache',type=Path)
    ap.add_argument('--sample',action='store_true')
    args=ap.parse_args()
    if args.cache:
        from replay import Replay
        replay(Replay(args.cache),args.sample)
    else:
        assert not args.sample
        verify()
