"""Numerical diagnostics for the same-dimensional entropy comparison.

The law in the first test is a single exponential with a flat middle,
multiplied by independent uniform coordinates. Both contraction variables
are evaluated from their definitions by integration. The last test
checks the limiting constant on a slightly tilted cube in each dimension.
"""
from math import exp, log, log1p
from fractions import Fraction as F
import numpy as np
from scipy.special import roots_legendre


def gauss(n):
    u,w=roots_legendre(n)
    return (u+1)/2,w/2


def plateau(n,b,nodes):
    # W=(|X_1|-b)_+ has an atom b/(b+1) at zero, else exponential(1).
    # The cap variables are inactive at the atom. Smooth the contraction
    # at the point where the contracted sample enters the flat interval.
    u,w=gauss(nodes)
    y=44*u
    p=44*w*np.exp(-y)/(b+1)
    # E_U exp(-W(UX)) = e^-y + integral_0^y e^-t ((b+t)/(b+y))^n dt
    t=np.outer(y,u)
    a=((b+t)/(b+y[:,None]))**n
    T=-np.log(np.exp(-y)+y*((np.exp(-t)*a)@w))
    m=1/(b+1)
    v=2*m-m*m
    loss=m-n/2*log1p(p@np.expm1(2*T/n))
    # E_S D_S = integral_0^y ((b+t)/(b+y))^n dt. Evaluate separately
    # by an antiderivative to test the rate comparison at integer n.
    scaled=n*p@(y*(a@w))
    cross=n/(n+1)*p@((b+y)*(1-(b/(b+y))**(n+1)))
    assert abs(cross-scaled)<3e-9
    assert abs(m-p@y)<1e-11 and abs(v-(p@(y*y)-m*m))<1e-11
    return np.array([v,scaled,loss])


def height_test():
    # For k=2 the joint density integrates to the stated survival
    # function on [a,infinity) x [b,infinity). Check several pairs by
    # direct integration, including a=b=0 and asymmetric weights.
    u,w=gauss(280)
    for eps in (.02,.5,.91):
        for a,b in ((0.,0.),(.7,1.5),(2.1,.4)):
            x=a+33*u[:,None]
            y=b+33*u
            ratio=(1-eps)*np.exp(2*y)+eps*np.exp(2*x)
            p=(1-eps)*np.exp(2*y)/ratio
            g=3*p*(1-p)/np.sqrt(ratio)
            target=1/np.sqrt((1-eps)*exp(2*b)+eps*exp(2*a))
            assert abs(33**2*(w@g@w)-target)<2e-10
    print("joint height survival, 9 quadratures passed")


def near_peak():
    # Radius in the unit cube in its own norm. Use the actual power
    # density proportional to exp(-eps*r), with E r^2 as the inertia ratio.
    u,w=gauss(160)
    for d in (1,3,10,100):
        # Integrate r directly and normalize the quadrature at eps=0.
        base=d*w*u**(d-1)
        base/=base.sum()
        r2=base@(u*u)
        def gap(eps):
            tilt=base*np.exp(-eps*u)
            Z=tilt.sum()
            m=eps*(tilt@u)/Z
            return (log(Z)+m-d/2*log(tilt@(u*u)/(Z*r2)))/m
        got=2*gap(.0005)-gap(.001)
        assert abs(got-1/(d+3))<3e-8
        # Conditional moments E[r^k]=d/(d+k).
        x=F(d,d+1)
        assert F(d,2)*(F(d,d+3)/F(d,d+2)-x)/x==F(1,d+3)
    print("small tilt of a cube, 4 limiting ratios 1/(d+3) checked")


def binary_test():
    # Atom at zero plus unit exponential. For b large this is the rare
    # information branch of the binary split in the manuscript.
    r=12.
    x,w=gauss(136)
    for b in (30.,1000.,100000.):
        y=np.r_[0.,x*r,r+(50-r)*x]
        p=np.r_[b,r*w,(50-r)*w]*np.exp(-y)/(1+b)
        x2=(b+y)**2
        x2[0]=b*b/3
        u=np.minimum(y/r,1)
        var=p@(y*y)-(p@y)**2
        sigma=p@x2
        information=cost=0.
        for sign in (1,-1):
            ratio=1+sign*u
            mass=p@ratio
            prob=mass/2
            C=(p*ratio)@x2/mass
            mask=ratio>0
            information+=(p[mask]*ratio[mask])@np.log(ratio[mask]/mass)/2
            cost-=prob*log(C/sigma)/2
        assert information-cost>var/(16*r*r)
        assert cost>=0 and cost/information<.25
    print("clipped binary observation, 3 positive net gains")


def main():
    near_peak()
    height_test()
    binary_test()
    for b in (0.,1.,10.):
        prev=0.
        for n in (6,20,60,150):
            ref=plateau(n,b,216)
            test=plateau(n,b,168)
            assert max(abs(ref-test))<2e-8
            v,scaled,loss=ref
            assert scaled>prev and loss>0
            prev=scaled
            if b==0:
                assert abs(scaled-n/(n+1))<2e-9
            print("b=%2d d=%3d  v=%.7f  n E[D_S]=%.7f  body gap=%.9f" %
                  (b,n-2,v,scaled,loss))


if __name__=="__main__":
    main()
