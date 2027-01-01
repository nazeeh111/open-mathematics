"""Re-extract signed returns from physical packed tiles, including larger counts.

The extraction reads only physical endpoint coordinates. The augmented cases
append full period strips and use both possible orientations in the corner.
"""
from collections import Counter
from functools import lru_cache
from return_sweeps import solve
assert __debug__
stats=Counter()


def regular(x,y,W,H,u,v):
    assert W%u==H%v==0
    for j in range(y,y+H,v):
        for i in range(x,x+W,u):
            yield i,j,u,v


def expand(L,W,H,a,b,d,w,h,pad):
    for rank in range(L.count):
        yield L.tile(rank)
    if pad is not None:
        P=a*b
        yield from regular(W,0,P,d*a*w,b,a)
        yield from regular(W,d*a*w,P,H-d*a*w,a,b)
        yield from regular(0,H,d*b*h,P,b,a)
        yield from regular(d*b*h,H,W-d*b*h,P,a,b)
        u,v=(b,a) if pad else (a,b)
        yield from regular(W,H,P,P,u,v)


def extract(W,H,a,b,d,z,sgn,f,tiles):
    """Independent endpoint retraction by direct subtraction."""
    l=z*d
    h=next(h for h in range(1,a) if (b*h-sgn)%a==0)
    w=(b*h-sgn)//a
    X=(W-d*sgn)//a
    Y=(H+l*sgn*f)//b
    A=W*H%(a*b)
    S=A//l
    m=S+d*f
    g=(f*X-m*w)//b
    k=(Y-z*m*h)//a
    assert g<0
    j0=l if f==-1 else 0
    @lru_cache(None)
    def horizontal(t):
        while True:
            i=(sgn*t)%a
            if i<=d:return (t-sgn*i)//a,i
            t-=b
    @lru_cache(None)
    def vertical(t):
        while True:
            j=(j0-sgn*t)%b
            if j<=l:return (t+sgn*(j-j0))//b,j
            t-=a

    boxes=Counter()
    starts=Counter()
    C=0
    area=0
    count=0
    for x,y,u,v in tiles:
        count+=1
        assert 0<=x<=W-u and 0<=y<=H-v
        left,i=horizontal(x)
        right,I=horizontal(x+u)
        bot,j=vertical(y)
        top,J=vertical(y+v)
        if u==a:
            assert i==I and j==J and right-left==top-bot==1
            area+=1
            continue
        C+=1
        if left==right or bot==top:continue
        assert I==(i+1)%(d+1) and J==(j+1)%(l+1)
        assert right-left==(b-d*w if i==d else w)
        assert top-bot==(a-l*h if j==l else h)
        boxes[i,j]+=1
        area+=(right-left)*(top-bot)
        if i==d:starts[left%w]+=l if j==l else -1
    assert count==W*H//(a*b) and area==X*Y
    expected=Counter((-r*b)%w for r in range(1,-g+1)) if f==1 else Counter(
        (r*b)%w for r in range(-g))
    assert all(starts[x]==l*expected[x] for x in starts.keys()|expected.keys())
    lam=boxes[d,l]
    assert all(boxes[i,l]==k+lam for i in range(d))
    assert all(boxes[d,j]==g+lam for j in range(l))
    assert C==l*m*w*h+l*g*a*w+d*k*b*h+lam*a*b
    stats['extractions']+=1
    stats['physical tiles']+=count
    stats['broad return boxes']+=l*(g+lam)
    stats['double returns']+=lam
    stats['strictly above floor']+=lam>-g


def run():
    for d,z,w,h,t,nu,S,E,f in [
        (2,1,4,5,5,-1,15,2,1),
        (2,1,5,7,0,1,13,2,1),
        (2,1,3,4,5,1,5,2,-1),
        (2,1,3,4,5,-1,2,2,-1),
        (2,2,3,4,5,1,5,2,-1),
        (3,1,4,5,5,-1,15,2,1),
        (3,1,3,4,4,1,4,2,-1)
    ]:
        a,b=(h*t+nu,w*t+nu) if t else (25,18)
        assert h*b-w*a==nu
        m=S+d*f
        W=a*f*(m*w-E*b)+d*nu
        H=b*(z*m*h+E*a)-d*z*f*nu
        ok,L=solve(W,H,a,b,signs=(nu,nu*f),span=d,repeat=z)
        assert ok,(W,H,a,b,d,z,E,f)
        for pad in ([None,False,True] if f==1 and z==1 else [None]):
            extra=0 if pad is None else a*b
            extract(W+extra,H+extra,a,b,d,z,nu,f,expand(L,W,H,a,b,d,w,h,pad))
    print('PASS',dict(stats))

if __name__=='__main__':run()
