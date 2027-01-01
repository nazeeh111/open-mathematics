"""Exact witnesses for the temperature and variance comparisons.

The nonadditive test uses L=8 and epsilon=exp(-8). The variance is I^2.
Its proposed upper bound is 2IJ. The script proves the strict separation
using the inequalities obtained by integration in the manuscript. It also
checks a mixed-temperature comparison for a two-variable log-concave law.
"""
from fractions import Fraction as F
from math import factorial


def exp_bounds(x):
    """Upper and lower bounds for exp(x), x between 0 and 8."""
    assert 0 <= x <= 8
    n = 60
    s = sum(x**k/F(factorial(k)) for k in range(n+1))
    remainder = x**(n+1)/F(factorial(n+1))/(1-x/(n+2))
    return s, s+remainder


def log_bounds(x):
    """Bound log(x) by a convergent odd power series, for x >= 1."""
    assert x >= 1
    t = (x-1)/(x+1)
    s = sum(2*t**k/k for k in range(1,100,2))
    return s, s+2*t**101/(101*(1-t*t))


def wrong_inverse():
    eps = 1/exp_bounds(F(8))[0]
    I = 1/exp_bounds(1+eps)[1]
    J = F(9,64)*exp_bounds(eps)[1]
    assert I>F(3677,10000) and 2*J < F(2814,10000)
    assert I*(I-2*J)>F(317,10000)
    print("nonadditive test, variance minus proposed energy > 317/10000")


def dependent():
    # In the plane take the potentials |x|, |y|, |x+y|.
    # Splitting the six cones in cyclic order gives
    # Z(t)=4(t1+t2+t3)/((t1+t2)(t1+t3)(t2+t3)).
    # The three energies at t=1 have equal mean 2/3 by symmetry.
    def Z(x,y,z):
        return 4*(x+y+z)/((x+y)*(x+z)*(y+z))
    def log(x):
        if x>=1:
            return log_bounds(x)
        a,b=log_bounds(1/x)
        return -b,-a
    init = Z(F(1),F(1),F(1))
    assert init == F(3,2)
    # The linear terms cancel. The log gap is
    # log Z(1) - log Z(t) - (2/3) log(t1*t2*t3).
    for t in [(F(1,2),F(3),F(2)),(F(2,3),F(1,3),F(5,3)),
              (F(100),F(1,100),F(1))]:
        a,b,c=t
        prod=a*b*c
        ratio=init/Z(a,b,c)
        # Strict comparison without transcendental approximation.
        assert ratio**3 > prod**2
        lo,hi=log(ratio)
        left,right=log(prod)
        # The extreme mixed case is checked by powers alone.
        if max(t)<=3:
            assert lo-F(2,3)*right>0
            assert hi-lo+F(2,3)*(right-left)<F(1,10**18)
    for u in (F(1,10),F(1),F(8)):
        assert Z(u,u,u)*u**2==init
    print("three dependent terms, mixed changes strict, equal temperatures exact")


if __name__=='__main__':
    wrong_inverse()
    dependent()
