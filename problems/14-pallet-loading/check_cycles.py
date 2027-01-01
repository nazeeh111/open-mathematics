"""Large-aspect contact orders and a two-period, nontrivial restoration."""
from bisect import bisect_left
from math import gcd
from random import Random
from types import SimpleNamespace

from cell_solver import Formula
from marked_lines import Bits,reduce_phases
from replay_cells import terrain
from shuffle_cells import Tape,encode,decode,dissect

assert __debug__
random=Random(384018)

def ranks(a,b,repeat):
    assert gcd(a,b)==1
    maxshort=0
    for trial in range(repeat):
        nlong=random.randrange(0,6)
        nshort=(6*b-2-nlong*b)//a
        seq=[0]*nshort+[1]*nlong+[-1]
        random.shuffle(seq)
        dims=a,b
        start=[[],[]]
        projection=[[],[]]
        expected={}
        pos=0
        holes=[]
        for kind in seq:
            if kind<0:
                holes.append(pos)
                pos+=1
                continue
            h=dims[kind]
            w=dims[1-kind]
            start[kind].append(pos)
            projection[kind].append(0)
            rect=(0,pos,w,h)
            for t in range(pos,pos+h):expected[t]=rect
            pos+=h
        assert 3*b-1<=pos<6*b
        d=1+pos.bit_length()
        owner=SimpleNamespace(dims=dims,tapes=[],bits=Bits(d),F=Formula())
        tape=Tape(owner,0,0,(0,pos),holes,projection,start)
        tape.portion(0,pos,False,'ranks')
        cap=(2*len(set(holes+[0,pos]))+nlong)*d
        assert owner.bits.i==cap
        owner.bits.finish(cap)
        restored=SimpleNamespace(dims=dims,tapes=[],bits=Bits(d,bytes(owner.bits.raw)),F=Formula())
        decoded=Tape(restored,0,0,(0,pos),holes,projection,[[],[]])
        decoded.portion(0,pos,False,'ranks')
        restored.bits.finish(cap)
        assert decoded.trace(restored.F.solve())==expected
        maxshort=max(maxshort,nshort)
    return maxshort

def two():
    a,b=13,14
    P=a*b
    W=H=2*P
    T=[]
    for x in range(0,W,b):
        for y in range(0,H,a):
            if (x,y)!=(3*b,9*a):
                T.append((x,y,b,a))
    X=W,H,a,b,len(T)
    defects=terrain(X[:4],T)
    holes={(x,y) for x in range(W) for y in range(H) if (defects[y]>>x)&1}
    keys,_=dissect(W,H,a,b,holes)
    old=min(x for x,y in holes)-1
    # The projection entering this vacancy is all phase zero, and
    # the prescribed dirty rank 9 exceeds its reduced length zero.
    order=sorted((y,x%w) for x,y,w,h in T if x<=old<x+w)
    short,undo=reduce_phases([c for y,c in order],b)
    first=min(y for x,y in holes)
    rank=bisect_left([y for y,c in order],first)
    assert len(undo)==2 and short==[] and rank==9 and old+1 in keys
    before,after={},{}
    code=encode(*X,T,before)
    out=decode(*X,code,after)
    assert before==after and out is not None and len(out)==len(T)
    assert terrain(X[:4],out)==defects
    print('two-period board',X,'old column',old,'hidden runs',len(undo),
          'vacancy rank',rank,'bytes',len(code),flush=True)
    print('reader',after,flush=True)

if __name__=='__main__':
    for b in [14,27,103,503,1201]:
        print('ranks',13,b,'tests',20,'most short contacts',ranks(13,b,20),flush=True)
    two()
    print('PASS')
