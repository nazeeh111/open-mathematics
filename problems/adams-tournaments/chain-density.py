"""Critical coordinates and descent area for a cyclic three-block quotient."""
from math import expm1, log, prod


def invert(f,target,lo,hi):
    for _ in range(65):
        mid = (lo+hi)/2
        if f(mid)<target:
            lo = mid
        else:
            hi = mid
    return (lo+hi)/2


def critical(weights):
    def coordinate(t):
        return invert(lambda z:z/(-expm1(-z)),t,0,t)
    def product_at(t):
        return prod(expm1(coordinate(t*w)) for w in weights)
    lo = 1/min(weights)
    hi = 2*lo
    while product_at(hi)<1:
        hi *= 2
    scale = invert(product_at,1,lo,hi)
    return [coordinate(scale*w) for w in weights]


def area(a,b,cut):
    def square(x):return max(x,0)**2
    return (square(cut)-square(cut-a)-square(cut-b)+square(cut-a-b))/(2*a*b)


for weights in [(1,1,1),(1,2,3),(3,1,2),(4,1,1)]:
    z = critical(weights)
    density = 0
    for i in range(3):
        j,k = (i+1)%3,(i+2)%3
        a,b = 2*z[i],2*z[j]
        cut = log(expm1(z[k]))+z[i]+z[j]
        exact = area(a,b,cut)
        empirical = sum(a*(x+.5)/200+b*(y+.5)/200<cut
                        for x in range(200) for y in range(200))/40000
        assert abs(exact-empirical)<.006
        density += 2*weights[i]*weights[j]*exact/sum(weights)**2
    if len(set(weights))==1:
        assert abs(density-1/3)<1e-12
    print(weights, "density", f"{density:.8f}")
