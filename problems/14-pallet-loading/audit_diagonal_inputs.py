from diagonal_arrays import Pallet
from itertools import product
from collections import Counter
stats=Counter()
for A,B,a,b,n in [(560,569,13,15,1634),(4031,4058,31,33,15990),(936,949,17,19,2749),
                (26,27,5,7,19),(46,48,5,7,62),(19,19,3,5,24)]:
    for scale,swap,pair in product((1,12,2**127+1),(False,True),(False,True)):
        U,V=(B,A) if swap else (A,B)
        U,V=scale*U+scale-1,scale*V+scale//2
        w,h=(b,a) if pair else (a,b)
        r=Pallet(U,V,scale*w,scale*h)
        assert r.capacity==n and r.fits(n) and not r.fits(n+1)
        for k in {0,n//2,n-1}:
            x,y,g,d=r.tile(k)
            assert {g,d}=={a*scale,b*scale} and 0<=x<=U-g and 0<=y<=V-d
            stats['tiles']+=1
        stats['cases']+=1
for args in [(3,6,7,9),(10,15,1,3),(17,19,3,7),(3,0,3,5)]:
    try:r=Pallet(*args)
    except ValueError:stats['outside family']+=1
    else:raise AssertionError(args)
print('PASS',stats)
