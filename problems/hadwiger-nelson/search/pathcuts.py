"""Separation by the three-center inequality. All cut coefficients are linear
in the spectral masses once the witness is chosen. No grid interpolation is
used. The floating search is distinct from the proofs in checks/.
"""
import numpy as np
from scipy.special import j0, j1


def banks(t):
    # Unit ring, shrinking non-atomic ring and smoothed neighborhoods.
    radii = np.r_[0., .003, .01, 1/32, .05, .08, .12, .18, .23, .32, .4, .5]
    z = radii[:, None]*t
    v = 2*j1(z)/np.where(z==0.,1.,z)
    v[z==0.] = 1.
    v[:, -1] = 0.
    unit = j0(t)
    unit[-1] = 0.
    # Double sampling on a unit ring and an independent translated disk.
    return radii, v, unit


def cuts(t, mu):
    radii, bank, unit = banks(t)
    steps = np.r_[np.geomspace(.0003, .05, 15), np.arange(.055, .6, .005)]
    R = j0(np.outer(steps, t))
    Z = (1-R)*mu
    T = 1-2*R+j0(np.outer(2*steps,t))
    out = []
    for rad, f in zip(radii, bank):
        D = Z@(f*f)
        H = -(T@(mu*f*f))
        for r2, v in zip(radii[:8],bank[:8]):
            g = unit*v
            G = Z@(g*g)
            I = Z@(f*g)
            B = max(0., float(mu@(f*g)))
            # Minimise lambda*B+4 sqrt(D(D+2 lambda I+lambda^2 G)).
            # Clamping here affects only search quality, never validity.
            valid = 16*D*G > B*B
            corr = np.sqrt(np.maximum(D*G-I*I, 0)/np.maximum(16*D*G-B*B, 1e-24))
            lam = np.where(valid,np.maximum((-I-B*corr)/np.maximum(G,1e-18),0),0)
            L = np.maximum(D+2*lam*I+lam*lam*G, 0)
            eps = np.maximum(.01, np.sqrt(L/np.maximum(D,1e-18)))
            val = lam*B + 2*eps*D + 2*L/eps - H
            i = np.argmin(val)
            if val[i] >= -1e-7:
                continue
            a, e = float(lam[i]), float(eps[i])
            row = a*f*g + (1-R[i])*(2*e*f*f+2/e*(f+a*g)**2)+T[i]*f*f
            score = float(mu@row)
            if score < -1e-7:
                out.append((score, row, dict(test='path', radii=[float(rad),float(r2)],
                            step=float(steps[i]), multiplier=a, epsilon=e, margin=score)))
    return sorted(out, key=lambda x:x[0])[::5][:6]
