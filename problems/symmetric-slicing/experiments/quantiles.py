"""Numerical checks of the two-height argument on laws with an atom at zero.

Restrict exp(-(|x|-a)_+) to |x|<=a+B, and use the nonnegative half-axis.
The potential Y has unnormalized mass a at zero and density exp(-y)
on (0,B). Moving the second height changes an integration endpoint.
No random numbers, fitted quantile functions or sampled histograms are used.
"""
from math import exp, log, sqrt, fsum
import numpy as np
from scipy.optimize import brentq


def check_case(a, B, s, k, eps, order):
    x, weights = np.polynomial.legendre.leggauss(order)
    norm = a + 1 - exp(-B)

    def basis(z):
        # e^psi, psi', psi'' for the cutoff of the second height.
        z = np.asarray(z)
        m = np.logaddexp(log(1-eps), log(eps)+k*z)
        p = np.exp(log(1-eps)-m)
        return np.exp(z-m/k), p, -k*p*(1-p)

    def nodes(h, upper=B):
        # Integrate the atom exactly. Split at the kink of V_h.
        corner = (1+h)*a*exp(s-h)-a
        assert corner > 0
        edges = [0, min(upper, corner), upper]
        yy, ww = [0.], [a]
        for l, r in zip(edges, edges[1:]):
            if l == r:
                continue
            y = l+(r-l)*(1+x)/2
            yy.extend(y)
            ww.extend(weights*(r-l)/2*np.exp(-y))
        yy = np.array(yy)
        V = np.maximum(0, (yy+a)*exp(h-s)-(1+h)*a)
        return yy, np.array(ww)/norm, V

    def mass(h):
        y, w, V = nodes(h)
        return w @ basis(y-V)[0]

    def distribution(h, r):
        # Inner survival difference gives the CDF. Its derivative is
        # w_X(r) integrated over the active part of the interval.
        end = min(B, (r+(1+h)*a)*exp(s-h)-a)
        y, w, V = nodes(h, end)
        g, p, _ = basis(y-V)
        t, pt, _ = basis(y-r)
        return np.array([w@(g-t), w@(t*pt), w@(g*p*V)]) / mass(h)

    def quantile(h, u):
        return brentq(lambda r: distribution(h, r)[0]-u,
                      0., B+20, xtol=2.e-13, rtol=1.e-14)

    y, w, V = nodes(0.)
    g, p, d2 = basis(y-V)
    A = np.where(V > 0., exp(-s)*(y+a), 0.)
    pi = g*w/(g@w)
    beta = pi@(p*V)
    deficit = pi@(p*A-d2*V**2)-pi@((p*V-beta)**2)
    step = 0.001
    # Five-point derivative using only the total-mass integrals.
    vals = [log(mass(t*step)) for t in (-2, -1, 0, 1, 2)]
    dmass = fsum(z*t for z, t in zip(vals, (1, -8, 0, 8, -1))) / (12*step)
    ddmass = fsum(z*t for z, t in zip(vals, (-1, 16, -30, 16, -1))) / (12*step**2)
    assert abs(dmass+beta)<2e-8 and abs(ddmass+deficit)<2e-7 and deficit>0

    eta = np.array([.03, .16, .35, .5, .72, .85, .97])
    ratios, jac, values = [], [], []
    for h in (-step, 0., step):
        r = [quantile(h, z) for z in eta]
        f, density, cost = np.array([distribution(h, t) for t in r]).T
        assert max(abs(f-eta)) < 1e-10 and min(density)>0
        ratios.append(r)
        jac.append(1/density)
        values.append((cost-beta*f)/density)
    motion = np.array(ratios[2])-ratios[0]
    assert max(abs(motion/(2*step)-values[1]))<2e-5
    scale = sqrt(mass(step)*mass(-step))/mass(0.)
    for i in range(len(eta)):
        midpoint = (ratios[0][i]+ratios[2][i])/2
        density = distribution(0., midpoint)[1]
        assert density*sqrt(jac[0][i]*jac[2][i]) >= scale-1e-11
        for j in range(i+1, len(eta)):
            # Concavity of density composed with quantile puts its
            # minimum on a compact probability interval at an endpoint.
            M = max(jac[t][r] for r in (i,j) for t in (0,2))
            assert (scale*(motion[j]-motion[i])**2 <=
                    8*M*M*(1-scale)*(eta[j]-eta[i])+1e-11)
    return np.r_[deficit,beta,ratios[1],values[1]]


def main():
    cases = ((.25, 8, .50, 1.2, .003),
             (1., 10, .25, 2., .1),
             (1.5, 8, .10, 3.5, .02),
             (3., 6, .20, 4., .4),
             (5., 9, .08, 6., .01))
    for c in cases:
        low, high = (check_case(*c, m) for m in (144, 216))
        assert max(abs(low-high))<1e-8
        print("a=%4.2f B=%2d s=%.2f k=%3.1f  mass curvature %.8f  median speed %+.8f" %
              (*c[:4],high[0],high[12]))
    print("5 laws, 35 velocity comparisons and 105 quantile pairs at both quadrature orders")


if __name__ == "__main__":
    main()
