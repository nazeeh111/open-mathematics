"""Independent elimination of an order-nine action when 112 fixes the power.

No symmetry quotient on any of the three four-tuples is used here.
The integer enumeration in four_orbits.cpp can be run by replay.py.
"""
from functools import cache
from itertools import product
from math import isqrt

if not __debug__:
    raise SystemExit('Run with assertions enabled.')

ABC=((0,0),(1,0),(-1,0),(0,1),(0,-1),(-1,-1),(1,1))
NORMS={64,91,100}
ORBIT_REPORT=b"""orbits 0 136 58 174 1372512 7433 44 0
orbits 1 136 800 2400 261120000 1018272 4168 0
orbits 2 136 800 2400 261120000 1028980 4157 0
"""


def norm(x,y):
    return x*x-x*y+y*y


def central():
    box=list(product(range(-14,15),repeat=2))
    # The companion short norm must be an Eisenstein norm as well.
    first={norm(x,y)for x,y in box if (x-1)%9==y%9==0}
    assert first.intersection(167-norm(x,y)for x,y in box)==NORMS


@cache
def candidates(center,twist):
    keep=[]
    for digits in product(ABC,repeat=4):
        x,y=map(sum,zip(*digits))
        if center:
            if norm(1+9*x,9*y) not in NORMS:continue
        elif not any(a or b for a,b in digits) or (not twist and (x or y)):
            continue
        keep.append(digits)
    return keep


def root(p,d):
    assert all(p%r for r in range(2,isqrt(p)+1))
    return next(k for k in range(2,p)if pow(k,d,p)==1)


@cache
def images(p,center,twist):
    z,w=root(p,37),root(p,3)
    ev=[]
    for k in (1,2,4,8,-1,-2,-4,-8):
        a=w if k>0 else w*w%p
        v=[sum(pow(z,(k*pow(2,i+4*l,37))%37,p)*pow(a,(twist*l)%3,p)
               for l in range(9))%p for i in range(4)]
        ev.append((a,v))
    tab={}
    for word in candidates(center,twist):
        tab[word]=tuple((center+sum(t*(x+a*y)for t,(x,y)in zip(v,word)))%p
                        for a,v in ev)
    return tab


def reduce_pairs(g,p,pairs=None):
    # Each evaluation at (w,z^j) comes with its conjugate at (1/w,z^-j).
    U=images(p,1,0)
    R=images(p,0,g)
    Z=images(p,0,-g)
    values={v[:4]:v for v in Z.values()}
    assert len(values)==len(Z)
    w=root(p,3)
    b=w*w%p
    inv=[0]+[pow(i,-1,p)for i in range(1,p)]
    if pairs is None:pairs=product(U,R)
    total=0
    retry=[]
    for a,r in pairs:
        total+=1
        v,t=U[a],R[r]
        row=[]
        for j in range(4):
            x,y,l,h=v[j],v[j+4],t[j],t[j+4]
            det=(l*h-x*y)%p
            num=(b*x*x*h-y*l*l)%p
            if det:
                row.append(num*inv[det]%p)
            elif num:
                break
        else:
            if len(row)<4:
                retry.append((a,r))
                continue
            q=values.get(tuple(row))
            if q is None:continue
            # Both original equations are necessary.
            assert any((v[j+4]*t[j]+t[j+4]*q[j]+b*q[j+4]*v[j])%p or
                       (v[j]*t[j+4]+t[j]*q[j+4]+w*q[j]*v[j+4])%p
                       for j in range(4))
    return total,retry


def verify():
    central()
    for g in range(3):
        n,next_pairs=reduce_pairs(g,223)
        assert n==544*(2400 if g else 174)
        assert len(next_pairs)==(288 if g else 0)
        if next_pairs:
            tested,exceptions=reduce_pairs(g,1777,next_pairs)
            assert tested==288 and not exceptions
        print('Order-nine action',g,'nonzero second rows',n//544,
              'ordered row pairs',n,'retries',len(next_pairs),'survivors',0)


def replay(state):
    state.job('four_orbits',[state.compile('four_orbits')],out=ORBIT_REPORT)
    print('Integer triples checked',sum(int(x.split()[5])for x in ORBIT_REPORT.splitlines()))


if __name__=='__main__':
    verify()
