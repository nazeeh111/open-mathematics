"""Independent physical replay for marked_lines. Run with assertions enabled."""
from collections import Counter
from functools import lru_cache
from itertools import product
from math import gcd
from random import Random

import marked_lines as ml

wk=ml.wk
assert __debug__
rng=Random(378)
stats=Counter()


def hole_filling(W,H,a,b,n,seed):
    """Find a packing by lowest-free-cell search, independent of the codec."""
    order=[(a,b),(b,a),(1,1)]
    Random(seed).shuffle(order)
    @lru_cache(None)
    def extend(heights,holes):
        bottom=min(heights)
        if bottom==H:
            return () if not holes else None
        x=heights.index(bottom)
        for u,v in order:
            if u==1 and not holes:
                continue
            if bottom+v>H or x+u>W or max(heights[x:x+u])!=bottom:
                continue
            nextline=heights[:x]+(bottom+v,)*u+heights[x+u:]
            other=extend(nextline,holes-(u==1))
            if other is not None:
                return other if u==1 else ((x,bottom,u,v,1,1),)+other
        return None
    out=extend((0,)*W,W*H-n*a*b)
    extend.cache_clear()
    return out


def occupation(z,T):
    W,H,a,b,n=z
    used={}
    assert sum(c*r for x,y,u,v,c,r in T)==n
    for x,y,u,v,c,r in T:
        assert min(c,r)>0 and {u,v}=={a,b}
        assert 0<=x<=W-u*c and 0<=y<=H-v*r
        for i,j in product(range(c),range(r)):
            l,t=x+i*u,y+j*v
            for X,Y in product(range(l,l+u),range(t,t+v)):
                assert (X,Y) not in used
                used[X,Y]=l,t,u,v
    assert len(used)==n*a*b
    return used


def physical(X,T,test_changes=False):
    R=wk.reduce_pallet(*X)
    z=R.core
    assert R.answer is None
    W,H,a,b,n=z
    initial=occupation(z,T)
    code=ml.encode(*X,T)
    minimum,maximum=ml.limits(*X)
    assert minimum<=len(code)*8 and len(code)<=maximum
    U=ml.decode(*X,code)
    assert U is not None,(X,T,code.hex())
    final=occupation(z,U)
    assert initial.keys()==final.keys()
    # Reserve columns, then the parts of marked rows left in each stripe.
    raw=initial
    if W<H:
        W,H=H,W
        raw={(j,i):(y,x,v,u) for (i,j),(x,y,u,v) in initial.items()}
        out={(j,i):(y,x,v,u) for (i,j),(x,y,u,v) in final.items()}
    else:
        out=final
    p=a*b
    holes=sorted(set(product(range(W),range(H)))-raw.keys())
    assert len(holes)==z.waste
    bands=ml.Scheme.make(z).bands
    cols=list(range(p-1,W,p)) if bands else sorted({i for i,j in holes})
    vertical={(i,j) for i,j in raw if i in cols}
    need={raw[pt] for pt in vertical}
    if bands:
        rows={(i//p,j) for i,j in holes if (i+1)%p}
        for group,j in rows:
            for x in range(group*p,min(W,(group+1)*p-1)):
                if (x,j) in raw:
                    need.add(raw[x,j])
        stats['striped cases']+=1
    else:
        stats['short cases']+=1
    assert need<=set(out.values())
    reencoded=ml.encode(*X,U)
    if reencoded!=code:
        stats['different word after retiling']+=1
        assert ml.decode(*X,reencoded)==U
    assert wk.check_grids(R.original,R.lift(U))
    stats['transposed']+=z.W<z.H
    stats['cases']+=1
    stats['physical tiles']+=n
    stats['holes']+=len(holes)
    stats['reserved tiles']+=len(need)
    stats['retiled tiles']+=n-len(need)
    stats['different completion']+=initial!=final
    stats['bytes']+=len(code)
    if test_changes:
        for alt in (None,bytearray(code),code[:-1],code+b'\0',
                    bytes(maximum+1),b'',b'\xff'*len(code)):
            assert ml.decode(*X,alt) is None,(X,alt)
            stats['invalid words']+=1
        # Flipping bits may describe another valid packing. Check every success.
        for index in range(len(code)*8):
            mut=bytearray(code)
            mut[index//8]^=128>>(index%8)
            Q=ml.decode(*X,bytes(mut))
            stats['single-bit changes']+=1
            if Q is not None:
                occupation(z,Q)
                stats['other valid words']+=1
    return code


def simple():
    for a,b in [(2,3),(2,5),(3,4),(3,5),(4,5)]:
        for W,H in product(range(b,14),range(b,12)):
            q,holes=divmod(W*H,a*b)
            if not holes or holes>9 or q>19:
                continue
            X=W,H,a,b,q
            R=wk.reduce_pallet(*X)
            if R.answer is not None or tuple(R.core)!=X:
                continue
            T=hole_filling(*X,seed=W+H)
            if T is not None:
                code=physical(X,T,W==H and a==2 and b==3)
                if W==H and a==2 and b==3:
                    print('square',X,code.hex())
            else:
                stats['small negative cores']+=1
    for X in [(5,5,2,3,4),(13,8,2,3,17),(7,5,3,4,2),(11,11,2,3,20)]:
        T=wk.certificate(*X)
        code=physical(X,T,True)
        print('examples',X,code.hex())
        if X==(5,5,2,3,4):
            assert code==bytes.fromhex('4880')
            assert not ml.verify(*X,bytes.fromhex('4881'))


def family(t):
    """Section 8 of the allowed-waste kernel paper, two empty cells."""
    a=t
    b=t+1
    W,H=2*t*t+t+1,2*t*t+3*t+2
    X=(W,H,t,t+1,4*t*t+4*t+5)
    z=wk.reduce_pallet(*X).core
    assert z==wk.Instance(56,67,5,6,125)
    t=5
    W,H=z.W,z.H
    q=t*(t-1)
    S=t*t
    half=[(0,0,6,5,6,5),(0,S,5,6,4,7),
          (q,S+t,5,6,1,2),(q+t,S+2*t+1,5,6,1,1)]
    T=half+[(W-x-w*c,H-y-h*r,w,h,c,r) for x,y,w,h,c,r in half]
    T.extend((q+i*t,S+i*(t+1),6,5,1,1) for i in range(3))
    return X,T


def periods(t):
    W=6*t+4
    X=(W,5,2,3,5*t+3)
    R=wk.reduce_pallet(*X)
    assert R.periods==t-8 and R.core==wk.Instance(52,5,2,3,43)
    T=[(0,0,3,2,16,1),(0,2,2,3,24,1),(48,0,2,3,2,1),(48,3,3,2,1,1)]
    return X,T


def sharp(t):
    p=t*(t+1)
    X=p+t+1,t*t+1,t,t+1,p+1
    T=[(0,0,t+1,t,t,t-1),(0,t*(t-1),t,t+1,t+1,1),
       (p,0,t+1,t,1,t)]
    z=wk.reduce_pallet(*X).core
    assert z==X and z.waste==t+1
    code=ml.encode(*X,T)
    assert len(code)*8>=p
    stats['quadratic examples']+=1
    print('square order encoding',t,'orientation bits',p,'bytes',len(code))
    if t<=4:
        assert physical(X,T)==code


def far():
    for f in (family,periods):
        code=physical(*f(100))
        print('lift',f.__name__,code.hex())
        assert physical(*f(2**1200))==code
    for t in (2,3,4,7,13):sharp(t)
    # Do not enter a cell scan on a tiny word and a huge geometric core.
    args=(2**1200+1,5,2,3,1)
    assert wk.reduce_pallet(*args).answer is None
    lo,hi=ml.limits(*args)
    assert lo>2**1200
    def fail(*args):
        raise RuntimeError('allocated before length check')
    save=ml.record
    try:
        ml.record=fail
        assert not ml.verify(*args,b'')
        assert not ml.verify(*args,b'\xff'*128)
        assert not ml.verify(5,5,2,3,4,bytes(8))
    finally:
        ml.record=save
    assert ml.verify(6,6,2,3,6,b'')
    assert ml.verify(7,10,1,3,23,b'')
    assert not ml.verify(6,6,2,3,6,b'\x00')
    assert not ml.verify(6,6,2,3,7,b'')
    assert not ml.verify(5,5,False,3,4,b'')


if __name__=='__main__':
    simple()
    print('small cases',dict(stats),flush=True)
    far()
    print('PASS',dict(stats))
