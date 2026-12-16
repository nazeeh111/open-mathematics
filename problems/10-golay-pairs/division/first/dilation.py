# Positive controls.  Interleave two copies of base classes in all ways, then
# use the same solver to check whether there are 16 at double length.
from tests import *
pairs=load()
def interleave(u,v):
    return tuple(w for i,j in zip(u,v) for w in (i,j))
with open('controls.txt','w') as out:
    for p in (5,13):
        for (a,lam),words in filters(pairs[2*p],p).items():
            w=interleave(a,(0,)*len(a))[:-1]
            assert gcd(*(i for i,t in enumerate(w) if t))==2
            print(p,4*p,len(w)-1,lam,*w,file=out)
            for x,y in words:
                for u,v in words:
                    X,Y=interleave(x,u),interleave(y,v)
                    assert accepts((w,lam),X,Y,p)
                    print(signs(X),signs(Y),file=out)
