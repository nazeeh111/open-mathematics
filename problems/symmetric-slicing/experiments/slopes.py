"""Check the one-coordinate averaging rule and its second variation.

Run with Python 3.10+, NumPy and SciPy. The first two checks are exact.
Quadrature tests are diagnostics and never serve as proof of the estimates.
"""
from fractions import Fraction as F
from math import exp, log
import numpy as np
from scipy.special import roots_legendre


def factored(v, m, t):
    ell = 1-t
    norm = t*t/2 - t*ell
    moment = t*t/2 - 3*t*ell + 3*ell**2
    return v*(t*(2*t-1) - 3*norm/2 + moment/2) - m*(2*t-1)**2/4


def exact():
    # Each expression is a polynomial of degree <= 2 in t and linear in v,m.
    # Integration against 1,t,t^2 is implemented by the three Simpson weights.
    nodes = (F(0), F(1,2), F(1))
    weights = (F(1,6), F(2,3), F(1,6))
    for k in range(3):
        assert sum(w*x**k for x, w in zip(nodes, weights)) == F(1,k+1)
    for v, m in ((1,0), (0,1), (1,F(549,100))):
        integral = sum(w*factored(v,m,t) for t,w in zip(nodes, weights))
        assert integral == F(6*v-m, 12)
    assert integral == F(17,400) > F(1,25)
    print("rational coefficients 1/2 and -1/12, worst allowed gain 17/400")


def gauss(n):
    x, w = roots_legendre(n)
    return (1+x)/2, w/2


def restoration():
    x,w = gauss(64)
    for z in (-7., -1., 0., .99, 1., 1.01, 2., 4., 12.):
        lo = max(0.,1-1/z) if z>1 else 0.
        t = lo+(1-lo)*x
        c = exp(z-1)/z if z>1 else 1.
        mass = (1-lo)*(w @ (np.exp(t*z)*np.maximum(1-(1-t)*z, 0)))
        assert abs(mass/c-1) < 2e-13
        if z==4.:
            assert mass > 5
            print("z=4 without correction %.9f, corrected %.9f" % (mass,mass/c))


def plateau(b, step, n):
    # f(x) proportional to exp(-(|x|-b)_+).
    # r=|x| is uniform on [0,b] with probability b/(1+b).
    # Otherwise r=b+Exp(1). Conditional second moments suffice by symmetry.
    u,w = gauss(n)
    mass_tail = 1/(b+1)
    v = 2*mass_tail-mass_tail**2
    c = (b*b*b/3+b*b+2*b+2)/(b+1)
    m = (b*b+4*b+6)/(b+1)/c - mass_tail
    coefficient = (6*v-m*m)/(12*v)
    total = cov = gain = 0.
    for t,wt in zip(u,w):
        # Integrate in the potential r-b. Split where C changes formula and
        # at the cap, retaining the plateau atom separately. Truncate at 80.
        split = min(80.,mass_tail+1/step)
        end = min(80.,mass_tail+1/(step*(1-t)))
        a = np.r_[0.,u*split,split+(end-split)*u]
        p = np.r_[b,w*split,w*(end-split)]*np.exp(-a)*mass_tail
        r2 = (b+a)**2
        r2[0] = b*b/3
        Y = a-mass_tail
        z = step*Y
        zplus = np.maximum(z,1.)
        logC = zplus-1-np.log(zplus)
        width = np.maximum(1-(1-t)*z,0)
        change = t*z-logC
        q = p*width*np.exp(change)
        N = q.sum()
        # Compute the entropy from the density on (x,y), without using
        # cancellation of the horizontal entropy or linear covariance.
        B = q@r2/(N*c)
        vertical = q@(width**2)/N
        gap = (q@(change-Y))/N - log(N) + (log(B)+log(vertical))/2
        total += wt*N
        cov += wt*N*B
        gain += wt*N*gap
    assert max(abs(1-total),abs(1-cov)) < 2e-11
    return gain/(step**2*v), coefficient


def diagnostic():
    print("plateau     direct gain/(step^2 v) at .02, .01, .005     predicted limit")
    for b in (0, 1, 9, 999):
        values = []
        for step in (.02, .01, .005):
            measured, target = plateau(b,step,80)
            check,_ = plateau(b,step,112)
            assert measured > 1/50 and abs(check-measured)<5e-7
            values.append(measured)
        assert abs(values[-1]-target)<.003
        assert abs(2*values[-1]-values[-2]-target)<.001
        print("%7d   %12.8f %12.8f %12.8f  %18.8f" % (b,*values,target))


if __name__=="__main__":
    exact()
    restoration()
    diagnostic()
