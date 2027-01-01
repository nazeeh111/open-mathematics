"""Deterministic tests on coupled active and transverse coordinates.

Let r be the norm in the k-dimensional first block. At r the remaining
d-k coordinates range over (1-r/n^2) times a symmetric body. The density
on this convex support is proportional to exp(-r). Section volumes,
the height law, the radial pushforward and the integrated determinant
loss are computed separately.
"""
from math import log, log1p, lgamma
import numpy as np


def evaluate(k, n, points):
    h = n-2-k
    assert k >= 1 and h > 0
    # Integrate to 80 using the same interval for the level and radius.
    # All tails here are suppressed by exp(-t) times a fixed polynomial.
    u, weights = np.polynomial.legendre.leggauss(points)
    t = 40*(u+1)
    w = 40*weights
    b = n*n
    assert b > 80
    taper = np.log1p(-t/b)
    base = w*t**(k-1)*np.exp(-t+h*taper)
    integral = base.sum()
    law = base/integral
    m = law@t
    v = law@((t-m)**2)
    r2 = law@(t*t)
    s2 = law@np.exp(2*taper)

    # Independently compute the conditional covariance at each height
    # using absolute levels, without exponentiating the original density.
    radius = t[:,None]*(u+1)/2
    logs = np.log1p(-radius/b)
    masses = (t[:,None]/2)*weights*radius**(k-1)*np.exp(h*logs)
    volume = masses.sum(axis=1)
    levels = w*np.exp(-t)*volume/integral
    horizontal = (masses*(radius*radius)).sum(axis=1)/volume/r2
    transverse = (masses*np.exp(2*logs)).sum(axis=1)/volume/s2
    assert abs(levels.sum()-1)<2.e-10
    assert abs(levels@horizontal-1)<2.e-10
    assert abs(levels@transverse-1)<2.e-10
    ent = levels@(t-np.log(volume/integral))
    level_gap = ent-1+.5*(levels@(k*np.log(horizontal)+h*np.log(transverse)))
    target = t**2/((k+1)*(k+2))
    cov_error = np.sqrt(levels@(k*(horizontal-target)**2+h*(transverse-1)**2))

    # Expectation over an independent rate-one exponential E.
    # Center to avoid losing precision on the O(n^-2) gap.
    inner = np.outer(t, -np.expm1(-t/n))
    L = np.log1p(np.expm1(inner)@(w*np.exp(-t)))
    T = t-L
    delta = -n/2*log1p(law@np.expm1(2*(T-m)/n))
    ell = m-delta
    image_shift = (ell-T)/n
    chi = law@np.expm1(2*image_shift)
    radial_cost = law@(np.expm1(image_shift)**2*(k*t*t/r2+h*np.exp(2*taper)/s2))
    # Independent check of the new radius from its integral formula.
    # A(t) = sum_{j>=0} t^j / ((n+1)...(n+j)).
    total = np.ones_like(t)
    term = total.copy()
    for j in range(1, 275):
        term *= t/(n+j)
        total += term
    assert max(abs(n*image_shift - (ell-t+np.log(total))))<1.e-10
    assert abs(law@np.exp(-2*image_shift)-1)<1.e-11
    assert delta>0 and chi>0 and radial_cost>0
    return np.array([m,v,n*n*delta,level_gap,cov_error,n*radial_cost,n*n*chi])


def main():
    for k in (1,2,4,7):
        level = lgamma(k+1)+k-(k/2)*log((k+1)*(k+2))
        expected = np.array([k,k,k*k/2+k/6+k,level,0,k,4*k])
        print("k=%d   mean   variance   n^2 gap   level gap   covariance error   n cost   n^2 chi" % k)
        previous = None
        for n in (32,128,512,2048):
            low = evaluate(k,n,142)
            high = evaluate(k,n,204)
            assert np.max(abs(low-high))<1.5e-6
            assert high[0]<k and high[1]<k
            error = np.abs(high-expected)
            # The asymptotic statement makes no prediction about monotonicity
            # of the finite errors. In particular k=4 has strong cancellation.
            assert np.max(n*error/(1+expected))<10
            if n >= 512:
                assert np.all(error<previous*.7)
            previous = error
            print("n=%-3d  " % n+"  ".join("%.7f"%x for x in high))
        print("limit  "+"  ".join("%.7f"%x for x in expected))
        assert np.max(previous/(1+expected))<.005


if __name__ == "__main__":
    main()
