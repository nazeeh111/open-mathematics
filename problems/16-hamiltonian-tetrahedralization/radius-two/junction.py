"""Exact risky upper-pair junction tests. Coordinates all retained.

The lower pair belongs to an octahedral root. The tetrahedral child
gives the flat case at the watched label, a further stacked vertex and
a flip in that child give the strict case through the watched label.
Use the existing project auditor for intersections and face counts.
"""
from itertools import combinations
from pathlib import Path
from fractions import Fraction as F
from math import lcm
from collections import Counter
import sys
auditor = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parents[1] / 'cactus-meshes'
sys.path.insert(0, str(auditor.resolve()))
from audit import Audit

stats=Counter()

def point(v):
    d=lcm(*(F(t).denominator for t in v))
    return tuple(int(t*d)for t in v)+(d,)

def data(d,m):
    P={'g':(0,-3,0),'c':(0,3,0),'p':(0,0,3),'r':(0,0,-3),
       'a':(2,0,d),'b':(-2,0,d),'t':(1,2,(5-d)/2)}
    if m:P['f']=tuple((m*(a+c+t)-p)/(3*m-1)for a,c,t,p in zip(P['a'],P['c'],P['t'],P['p']))
    return {q:point(v)for q,v in P.items()}

def cells(word):return [tuple(sorted(t))for t in word.split()]

def hit(A,u,v,tri):
    a,b,c=tri
    assert A.sign(tri,u)*A.sign(tri,v)<0
    s=[A.sign((u,v,i),j)for i,j in ((a,b),(b,c),(c,a))]
    assert max(s)*min(s)>=0
    assert s.count(0)<2
    return ['ab','bc','ca'][s.index(0)] if 0 in s else 'strict'

def check(P,V,word,cyc=False,ends=()):
    A=Audit({i:P[i]for i in V})
    order=cells(word)
    faces=A.mesh(order,path=bool(ends),cycle=cyc)
    for t,f in zip(order[::max(1,len(order)-1)],ends):
        assert set(f)<=set(t) and tuple(sorted(f)) in faces
    stats['meshes']+=1
    stats['pairs']+=A.pairs
    return A

def test(d,m):
    P=data(d,m)
    base='gpac gpbc grac grbc'
    Q='pact'+(' actf' if m else '')
    W='gpact'+('f'if m else '')
    A=check(P,'gpacrb',base)
    assert len(A.facets)==8
    assert hit(A,'a','b','gpc')==('ca' if d==0 else 'strict')
    root=check(P,list(P),base+' '+Q)
    assert [z for z in root.facets if len(z)>3]==[set('pcbt')]
    check(P,W.replace('g',''),Q)
    check(P,W,'gpac '+Q)
    cone='gpat gptc gact' if not m else 'gpat gptc gtcf gcaf gtaf'
    check(P,W,cone,cyc=True)
    if not m:
        marked=cycle=cone
        first='gpat btgp btgc gact'
        second='btgp gpat gact btgc'
        tip='t'
    else:
        # Strict flip at gtc makes the watched owner move from t to f.
        assert hit(root,'p','f','gtc')=='strict'
        marked='gpat gtaf gptf tpfc gpcf gacf'
        cycle='gpat gtaf gacf gpcf tpfc gptf'
        first='gpat gtaf gptf tpfc bfpc bfgp bfgc gacf'
        second='bfgp bfpc tpfc gptf gpat gtaf gacf bfgc'
        tip='f'
    check(P,W,marked,ends=('gpa','gac'))
    check(P,W,cycle,cyc=True)
    for word in [marked,cycle]:
        ordered=cells(word)
        t=next(t for t in ordered if set('gpc')<=set(t))
        assert set(t)==set('gpc'+tip)
        k=ordered.index(t)
        if m:
            assert any(set(t)&set(ordered[k+i])==set('pcf') for i in [-1,1])
        else:assert tuple(sorted('pct'))in root.support
    assert hit(root,'b',tip,'gpc')==('strict' if m else 'bc')
    check(P,W+'b',first,ends=('gpa','gac'))
    check(P,W+'b',second,ends=('gpb','gbc'))
    check(P,list(P),first+' grac grbc',ends=('gpa','grb'))
    check(P,list(P),second+' grbc grac',ends=('gpb','gra'))
    stats[('aligned' if not d else 'strict')+' / '+('strict' if m else 'flat')]+=1

if __name__=='__main__':
    for d in [F(0),F(1),F(1,2),F(1,2**80)]:
        for m in [0,8,2**30]:test(d,m)
    print(dict(stats))
