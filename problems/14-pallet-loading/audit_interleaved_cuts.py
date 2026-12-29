"""Verify both families, including the finite residue calculations.

Run python3 -B -u audit_interleaved_cuts.py. Assertions must be enabled.
"""
from collections import Counter
from functools import lru_cache
from math import gcd

import interleaved_layers as il
from interleaved_cuts import opening, middle, BANDS, BLOCKS, THRESHOLD, middle_profile
from audit_interleaved_layers import check_tiles


def finite_states(height,m,D,horizontal,vertical):
    """On each height close horizontal joins, then all nonempty vertical sums."""
    layers=[set()]
    for h in range(1,height+1):
        base=set()
        for (w,y),u in (((1,1),1),(horizontal,0),(vertical,0)):
            if y==h:
                base.add((w%m,u))
        for cut in range(1,h):
            for x,u in layers[cut]:
                for v in range(D-u+1):
                    if (x,v) in layers[h-cut]:
                        base.add((x,u+v))
        closure=set(base)
        active=list(base)
        while active:
            x,u=active.pop()
            for y,v in base:
                if u+v<=D:
                    z=((x+y)%m,u+v)
                    if z not in closure:
                        closure.add(z)
                        active.append(z)
        layers.append(closure)
    return tuple(map(len,layers[1:])),sorted(u for x,u in layers[-1] if x==0)


def closure():
    small=finite_states(8,12,4,(4,2),(3,3))
    large=finite_states(16,35,28,(7,3),(5,4))
    assert small==((4,9,12,9,5,12,8,9),[0])
    assert large==((28,14,50,154,44,110,90,119,145,112,70,315,255,166,170,280),
                  [0,12,18,19,20,21,22,23,24])
    for t,bands in enumerate(BANDS):
        assert sum(bands)==t and min(bands)>=0 and max(bands)<=7
        d=(0,2,3,4,6,7,8,9,9,10,11,12,12,14,15,16,17,18,18,19,20)[t]
        costs=[-(-5*v//7) for v in bands]
        assert max(costs)+sum(costs)==d
        waste=21*(d-1)-20*t
        assert waste<=28 and waste not in large[1]
    print("Finite joins",small,large,flush=True)


def cut_table(width,height,horizontal,vertical):
    """Independent exact recursion over actual lengths and every integral cut."""
    w,h=horizontal
    a,b=vertical

    @lru_cache(None)
    def f(x,y):
        answer=[(x//w)*(y//h)]+[0]*((x//a)*(y//b))
        if answer[0] and len(answer)>1:
            for axis in range(2):
                for z in range(1,(x,y)[axis]//2+1):
                    i1,i2=((z,y),(x-z,y)) if not axis else ((x,z),(x,y-z))
                    for i,u in enumerate(f(*i1)):
                        for j,v in enumerate(f(*i2)):
                            if u+v>answer[i+j]:
                                answer[i+j]=u+v
        return tuple(answer)

    result=f(width,height)
    f.cache_clear()
    return result


def sliced(boxes):
    """Separate the supplied grids by cuts between bounding boxes."""
    if len(boxes)<2:
        return True
    for i in range(2):
        A=sorted(boxes,key=lambda z:z[i])
        extent=0
        for j,box in enumerate(A):
            if j and extent<=box[i]:
                return sliced(A[:j]) and sliced(A[j:])
            extent=max(extent,box[i+2])
    return False


def blocked(k,limit):
    """Check all four-row samples at once by extending one prefix per row."""
    visited=0
    def search(y,left,a,b,prev,cur,slack):
        nonlocal visited
        visited+=1
        if y==16:
            return left==0
        r=y%4
        prefix=max(prev[r:])
        if y in (1,2,5,14,15):
            choices=(0,)
        elif y==13:
            choices=(left,)
        else:
            choices=range(left+1)
        for x in choices:
            h=x+a+b
            loss=(7*h+4)//5
            remaining=slack-(5*loss-7*h)
            if remaining<0 or prefix+loss>limit:
                continue
            row=cur+(prefix+loss,)
            if r==3:
                old,new=row,()
            else:
                old,new=prev,row
            if search(y+1,left-x,x,a,old,new,remaining):
                return True
        return False

    found=search(0,k,0,0,(0,0,0,0),(),20*limit-21*k)
    return not found,visited


def sample_bounds():
    stats=Counter()
    deficits=(0,2,3,4,6,7,8,9,9,10,11,12,12,14,15,16,17,18,18,19,20)
    for t,d in enumerate(deficits):
        s=(5*t+6)//7
        z=(4*t+2)//3
        loss=max(s+(s+2)//3,(5*z+6)//7)
        assert d-loss==(t in THRESHOLD)
    for n in [1,2]:
        for t,r in sorted(THRESHOLD.items()):
            if n>=r:
                continue
            k=20*n-deficits[t]+1
            limit=21*n-t
            no,states=blocked(k,limit)
            assert no
            print("four rows",n,t,k,limit,states,flush=True)
            stats["negative pairs"]+=1
            stats["prefixes"]+=states
    # Literal geometry in the height-16 units, separate from the origin map.
    for t,boxes in BLOCKS.items():
        n=THRESHOLD[t]
        H=V=0
        cells=set()
        for v,x,y,c,r in boxes:
            w,h=(5,4) if v else (7,3)
            assert c>0 and r>0
            H+=c*r*(1-v)
            V+=c*r*v
            for u in range(x,x+w*c):
                for z in range(y,y+h*r):
                    assert 0<=u<35*n and 0<=z<16 and (u,z) not in cells
                    cells.add((u,z))
        assert H==20*n-deficits[t]+1 and V==7*n+t
        stats["positive blocks"]+=1
        stats["cells"]+=len(cells)
    print("Middle thresholds",stats,flush=True)


def plans():
    stats=Counter()
    need={4:2,5:2,6:2,7:1,8:3,11:2,14:2,15:2,16:2}
    assert THRESHOLD==need
    for g in range(1,10):
        for first,grow,factor in ((True,False,8),(False,False,28),(False,True,28)):
            for l in range(factor*g+1):
                pair=opening(g,l) if first else middle(g,l,grow)
                W,H,a,b=pair.problem
                assert il._floor_sum(W//b+1,a,-b,W)==sum(
                    (W//a)*x//(W//b) for x in range(W//b+1))
                assert [(H-i*b)//a for i in range(1+H//b)]==(
                    [4,2,1] if first else [5,4,2,1,0])
                if grow:
                    assert gcd(a,b)==1
                gu,allp=pair.guillotine,pair.unrestricted
                assert gu.horizontal<=allp.horizontal<=gu.horizontal+1
                if first:
                    assert allp.horizontal==il.maximum(W,H,a,b,l)
                    assert (gu.horizontal<allp.horizontal)==(l%8==4 and l>4)
                else:
                    q,t=divmod(l-7*g,21)
                    assert (gu.horizontal<allp.horizontal)==(
                        l>7*g and t in need and g-q>=need[t])
                    if l>=7*g:
                        assert gu.horizontal==il.maximum(W,H-b,a,b,l-7*g)
                assert sliced([(G.x,G.y,G.x+G.width*G.columns,G.y+G.height*G.rows)
                               for G in gu.plan])
                for row in (gu,allp):
                    args=(W,H,a,b,row.horizontal,l)
                    assert il.verify(*args,row.plan)
                    stats["plans"]+=1
                    if g<=3:
                        check_tiles(args,row.plan)
                        stats["literal cell checks"]+=1
                stats["separable"]+=1
                stats["strict separation gap"]+=gu.horizontal<allp.horizontal
                stats["max records"]=max(stats["max records"],len(allp.plan))
    for g in [1,2,3]:
        for first in [False,True]:
            pack=opening if first else middle
            W,H,a,b=pack(g,0).problem
            cut=cut_table(W,H,(b,a),(a,b))
            for l,k in enumerate(cut):
                assert k==pack(g,l).guillotine.horizontal
                stats["actual unit optima"]+=1
    print("Original units",stats,flush=True)


def giants():
    stats=Counter()
    for n in (64,257,1025):
        g=(1<<n)+3
        for t in range(8):
            pair=opening(g,8*(g//2)+t)
            assert pair.unrestricted.horizontal==il.maximum(*pair.problem,pair.vertical)
            stats["opening"]+=1
        for grow in (False,True):
            for t in range(21):
                pair=middle(g,7*g+21*(g//2)+t,grow)
                W,H,a,b=pair.problem
                assert pair.guillotine.horizontal==il.maximum(W,H-b,a,b,pair.vertical-7*g)
                for row in (pair.guillotine,pair.unrestricted):
                    ntiles=pair.vertical+row.horizontal
                    for i in (0,ntiles//2,ntiles-1):
                        x,y,w,h=il.tile_at(W,H,a,b,row.horizontal,pair.vertical,row.plan,i)
                        assert x+w<=W and y+h<=H
                        stats["tile reads"]+=1
                stats["middle"]+=1
    print("Large indices",stats,flush=True)


def transfer():
    stats=Counter()
    for g in range(1,6):
        a,b=5*g+2,7*g+3
        for W in (5*g*b,5*g*b+1,5*g*b+g,5*g*b+2*g+1):
            for H in (4*b,4*b+1,4*b+2,4*b+g):
                ok=(W//b==5*g and W//a==7*g and H//b==4
                    and [(H-i*b)//a for i in range(5)]==[5,4,2,1,0]
                    and all((W-x*b)//a==(7*(5*g-x))//5 for x in range(5*g+1)))
                for l in (0,1,7*g,7*g+4,7*g+7,7*g+8,28*g):
                    try:
                        pair=middle_profile(W,H,a,b,l)
                    except NotImplementedError:
                        assert not ok
                        stats["rejected"]+=1
                        continue
                    assert ok
                    grids=pair.guillotine.plan
                    assert sliced([(G.x,G.y,G.x+G.width*G.columns,G.y+G.height*G.rows)
                                   for G in grids])
                    for row in (pair.guillotine,pair.unrestricted):
                        check_tiles((W,H,a,b,row.horizontal,l),row.plan)
                        stats["accepted plans"]+=1
    print("Equivalent lengths",stats,flush=True)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    closure()
    plans()
    giants()
    transfer()
    sample_bounds()
