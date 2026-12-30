"""Independent grid minimum and signed-corner checks for mask_kernel."""
from functools import lru_cache
from itertools import product
from collections import Counter
from random import Random

from wide_masks import Mask,verify
from mask_kernel import Change,kernel,period_limit,_coords

counts = Counter()


def exact(mask,a,b):
    """Whole grids, going from the bottom-leftmost remaining unit cell."""
    W = mask.xs[-1]
    H = max([0]+[v for col in mask.columns for u,v in col])
    bits = sum((((1<<(r-l))-1)<<l)<<(j*W)
               for l,r,col in zip(mask.xs,mask.xs[1:],mask.columns)
               for u,v in col for j in range(u,v))

    @lru_cache(None)
    def visit(left):
        if not left:
            return ()
        if left.bit_count()%(a*b):
            return None
        y,x = divmod((left&-left).bit_length()-1,W)
        result = None
        for w,h in {(a,b),(b,a)}:
            for i in range((W-x)//w,0,-1):
                width = i*w
                if ((left>>(y*W+x))+1)%(1<<width):
                    continue
                for j in range((H-y)//h,0,-1):
                    height = j*h
                    covered = ((1<<width)-1)*(((1<<(height*W))-1)//((1<<W)-1))<<(y*W+x)
                    if covered&left!=covered:
                        continue
                    after = visit(left^covered)
                    if after is not None and (result is None or len(after)+1<len(result)):
                        result = ((x,y,width,height,w,h),)+after
                        if len(result)==1:
                            return result
        return result
    return visit(bits)


def small():
    vals = (0,2,3,6)
    for z in range(512):
        cols = []
        for x in range(3):
            col = []
            for y in range(3):
                if z>>(3*x+y)&1:
                    l,r = vals[y:y+2]
                    if col and col[-1][1]==l:
                        l = col.pop()[0]
                    col.append((l,r))
            cols.append(tuple(col))
        M = Mask(vals,tuple(cols))
        change = Change(M,2,3)
        t0 = exact(M,2,3)
        t1 = exact(change.mask,change.c,change.d)
        assert (t0 is None)==(t1 is None),(M,change.mask,t0,t1)
        if t0 is not None:
            assert len(t0)==len(t1)
            assert len(change.transform(t0))==len(t0)
            assert len(change.transform(t1,inverse=True))==len(t1)
            counts["positive masks"] += 1
        counts["independent minima"] += 1
    print("small",dict(counts),flush=True)


def varied():
    rng = Random(729318)
    for a,b in ((2,3),(1,7),(3,8),(11,7),(2**256+1,2**256+3)):
        p = a*b
        for _ in range(30):
            marks = sorted({0,p}|{rng.randrange(4*p) for x in range(3)})
            M = Mask(tuple(marks),tuple(((0,p),) for m in marks[1:]))
            change = Change(M,a,b)
            d = change.c
            values = sorted(t*p+i*a+j*b for t in range(-3,3)
                            for i,j in product(change.I,change.J))
            images = [change.forward(z) for z in values]
            assert all(u<v for u,v in zip(images,images[1:]))
            assert [change.backward(z) for z in images]==values
            for i in range(15):
                u,v = rng.sample(values,2)
                x,y = change.forward(u),change.forward(v)
                assert ((u-v)%a==0)==((x-y)%d==0)
                assert ((u-v)%b==0)==((x-y)%(d+1)==0)
            assert d<=3**(len(change.I)+len(change.J)-1)
            counts["order checks"] += 1

    # The rank map turns [0,3] and [4,6] into [0,3] and [2,6].
    M = Mask((0,3,4,6),(((0,6),),(),((0,6),)))
    ranks = Change(M,2,3,ranks=True)
    demand = ranks.corners()
    assert [[sum(v for (i,j),v in demand.items() if i<=x and j<=y)
             for x in range(6)] for y in range(6)]==[[1,1,2,1,1,1]]*6
    counts["overlap"] = 1

    for a,b in ((1,1),(2,3),(2**150+1,2**150+3)):
        p = a*b
        for height in (1,2**4000):
            W,H = p*2**6010,p*height
            M = Mask((-3,W-3),(((-5,H-5),),))
            M1,c,d = kernel(M,a,b)
            assert M1.xs==(0,c*d*period_limit(4))
            assert M1.columns==(((0,c*d*min(period_limit(4),height)),),)
            w,h = M1.xs[-1],M1.columns[0][0][1]
            assert verify(M1,c,d,((0,0,w,h,c,d),))
            counts["clipping"] += 1

    # A family for which the order constraints require exponential lengths.
    for n in (1,2,4,6):
        a = 4**(n+1)
        b = a+1
        p = a*b
        edges = sorted({0}|{q*4**j for q in (a,2*b,a+2*b) for j in range(n+1)})
        levels = tuple((2*i*p,(2*i+1)*p) for i in range(len(edges)-1))
        M = Mask(tuple(edges),tuple(levels[t:] for t in range(len(edges)-1)))
        ch = Change(M,a,b)
        assert ch.d>2**n
        counts["doubling"] += 1
    print("final",dict(counts),flush=True)


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    small()
    varied()
