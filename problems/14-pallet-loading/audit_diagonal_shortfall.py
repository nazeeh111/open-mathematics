"""Check the one-tile shortfall grids as rectangles and by tile access."""
from itertools import combinations,product
from diagonal_reader import Optimum,limit
cases=tiles=0
for a in [5,7,9,11,13,17,23,29,41,65,2**73+1]:
    for p,q in product(range(5),range(5)):
        for t in sorted(set(range(2,min(a-1,40)))|{a-2,a-3}):
            if p and q and t//2<=limit(p,q,t%2):
                continue
            o=Optimum(a,t,p,q)
            b=a+2
            assert not o.area
            assert o.W==(a*b*(2*p+1+t%2)+b+a*t)//2
            assert o.H==(a*b*(2*q+1+t%2)+a+b*t)//2
            assert o.W*o.H-o.n*a*b==t+a*b
            for f,g in combinations(o.grids,2):
                assert f[0]>=g[2] or g[0]>=f[2] or f[1]>=g[3] or g[1]>=f[3]
            n=0
            for x,y,u,z,w,h in o.grids:
                assert o.tile(n)==(x,y,w,h)
                n+=(u-x)*(z-y)//(w*h)
                assert o.tile(n-1)==(u-w,z-h,w,h)
                tiles+=2
            assert n==o.n
            cases+=1
print('PASS',cases,'one-below packings,',tiles,'boundary tile selections')
