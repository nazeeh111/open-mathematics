"""Small cases with a nonzero center or with errors on multiples of three."""
from functools import lru_cache
from itertools import product
from cosines import table

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

J=10**6
C=table()
W=(1,10,26)


def q(x):
    return sum(t*t for t in x)//2


@lru_cache(None)
def columns(bound):
    # q <= 4 here, and 4q >= 3 times the square of each coordinate.
    assert 0 <= bound <= 4
    values=[]
    for a,b in product(range(-2,3),repeat=2):
        x=(a,b,-a-b)
        if 0 < q(x) <= bound:
            values.append(x)
    return values


def lists(n,bound,rotate=False):
    # Normalize a nonzero orbit to the first by multiplication on j.
    def walk(pos,available):
        yield []
        if not available:return
        for i in range(pos,n):
            if pos==0 and i!=0:break
            for x in columns(available):
                if rotate and not pos and (x<x[1:]+x[:1] or x<x[2:]+x[:2]):continue
                for z in walk(i+1,available-q(x)):
                    yield [(i,x)]+z
    for z in walk(0,bound):
        if z:yield z


@lru_cache(None)
def effect(t,sites,x):
    # Supply the t=0 or t=1 entries and their negatives in the group.
    return tuple(2*sum(v*C[(37*(t+3*l)*r+9*j*k)%333]
                       for j in sites for l,v in enumerate(x))
                 for k in range(1,37) for r in ((1,) if t==0 else (1,4,7)))


def reject(f,m,both,budget):
    limit=167*J//m+budget
    for components in zip(*f):
        value=sum(components)
        if value < -limit or (both and value > limit):return
    raise ArithmeticError((m,both,tuple(map(sum,zip(*f)))))


def center(h,m,both):
    # Nonzero t=1 column at j=0, after the t=0 test.
    w=27889//((9 if both else 3)*m*m)-1
    if w < h*h+h:
        print('center',h,m,int(both),w,0)
        return
    sites={1:(1,),2:(1,-1),3:W}[h]
    r=(w-h*h)//h
    assert r<=4
    seen=0
    for z in lists(36//h,r,True):
        c=tuple(-h*sum(x[l] for i,x in z) for l in range(3))
        e=q(c)+h*sum(q(x) for i,x in z)
        if not q(c) or e>w:continue
        seen+=1
        rows=[effect(1,(0,),c)]
        rows.extend(effect(1,tuple(j*pow(2,i,37)%37 for j in sites),x) for i,x in z)
        reject(rows,m,both,4*e)
    print('center',h,m,int(both),w,seen,flush=True)


def middle(h,m):
    # Both Fourier bounds on V. Use one representative per pair of opposite orbits.
    s=W if h==3 else (1,)
    b=27889//(6*len(s)*m*m)
    seen=0
    if h==2:
        def real():
            def go(pos,n):
                yield []
                for i in range(pos,18):
                    if pos==0 and i:break
                    for a in (-2,-1,1,2):
                        if a*a<=n:
                            for w in go(i+1,n-a*a):
                                yield [(i,(2*a,-a,-a))]+w
            for z in go(0,b//3):
                if z:yield z
        seq=real()
    else:seq=lists(18//len(s),b)
    for z in seq:
        if sum(t[0] for i,t in z):continue
        seen+=1
        rows=[effect(0,tuple(j*pow(2,i,37)%37 for j in s),x) for i,x in z]
        reject(rows,m,True,4*len(s)*b)
    print('middle',h,m,b,seen,flush=True)


if __name__=='__main__':
    for m,h in ((49,1),(19,2),(21,3)):middle(h,m)
    for h,m in ((1,49),(2,25),(3,25)):center(h,m,False)
    for h,m in ((1,49),(2,19),(3,21)):center(h,m,True)
