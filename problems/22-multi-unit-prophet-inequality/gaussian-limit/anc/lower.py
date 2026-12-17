"""A signed sum of time densities for the Gaussian lower bound."""
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
from runpy import run_path

lib=run_path(str(Path(__file__).resolve().parent/'normal.py'))
moments,root,require=lib['moments'],lib['root'],lib['require']
ceil,floor=lib['ceil'],lib['floor']
P=lib['P']
mix=[(F(h),F(w,1000)) for h,w in
     [(F(1,2),-12),(F(6,5),-50),(2,473),(3,237),(4,352)]]
require(sum(w for h,w in mix)==1,'unit time')


def weight(r):
    return sum(w*h*h/(1+(h*h-1)*r)**2 for h,w in mix)


def time(r):
    return sum(w*h*h*r/(1+(h*h-1)*r) for h,w in mix)


def speed(n=1024):
    # All terms decrease except the term with h=6/5. Its derivative
    # is dominated by the term with h=2 throughout the interval.
    a=F(6,5)**2
    require(50*a*(a-1)<F(473*4*3,4**3),'monotone')
    require(time(1)==1 and weight(1)>0,'time map')
    total=0
    for i in range(n):
        l,r=F(i,n),F(i+1,n)
        low,hi=root(weight(r)),root(weight(l))+F(1,P)
        require(0<low<hi,'slope interval')
        # The secant through (low^2,low) and (hi^2,hi) lies below sqrt.
        total+=floor((time(r)-time(l)+low*hi/n)/(low+hi))
    return floor(moments(1,0)[0]*total)


@lru_cache(None)
def excess(z):
    # Bounds for E[(|Y-1/2|-(Phi(z)-1/2))_+] and proposal for its slope.
    d,e,q,u=moments(1,z)[:4]
    lower=upper=hint=0
    for h,w in mix:
        f,g,b,c=moments(1,h*z)[:4]
        require(f>0,'positive density')
        a=w/(h*h-1)
        l,r=a*(h*d*b/g-u),a*(h*e*c/f-q)
        lower+=min(l,r)
        upper+=max(l,r)
        hint+=w*(1-h*z*c/f)
    require(0<lower<=upper,'positive part')
    return floor(lower),ceil(upper),ceil(hint)


def price(z):
    # Only used to select a strike. Any nonnegative strike is valid.
    freq=excess(z)[2]
    l,r=0,4000
    while r-l>1:
        mid=(l+r)//2
        if 2*moments(1,F(mid,1000))[3]<=freq:
            r=mid
        else:
            l=mid
    return F(r,1000)


def bill(n=128):
    total=0
    for i in range(3*n+1):
        z=F(i,n)
        width=moments(1,z)[3]
        part=excess(z)[1]
        if i==3*n:
            q=F(29,10)
        else:
            t=F(i+1,n)
            width-=moments(1,t)[2]
            part-=excess(t)[0]
            q=price((z+t)/2)
        require(min(width,part,q)>=0,'strike interval')
        total+=ceil(2*width*moments(1,q)[5]+q*part)
    return total


def main():
    a=speed()
    b=bill()
    print('Brownian covariance floor at 1e-10',(a*10**10)//1)
    print('rearrangement ceiling at 1e-10',-((-b*10**10)//1))
    print('difference floor at 1e-10',((a-b)*10**10)//1)
    require(a-b>F(3107,20000),'lower certificate')
    print('Lower bound above 3107/20000 verified.')


if __name__=='__main__':
    main()
