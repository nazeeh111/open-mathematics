"""Independent convolution check of the scalar optimizer.

The Gaussian sums are truncated. The test integrates the positive
density on both sides of the channel and checks a non-Gaussian input.
This is a diagnostic. For interval enclosures use capacity.py.
"""
import numpy as np
from scipy.special import roots_legendre
from scipy.optimize import brentq


L=np.sqrt(12.)
x,w=roots_legendre(72)
u,du=x*L/2,w/2
J=np.arange(-40,41)


def output_moment(v):
    # Conditional distribution on the translates, per residue.
    y=u[:,None]+L*J
    z=np.exp(-.5*y*y/v)
    return du@((z*y*y).sum(axis=1)/z.sum(axis=1))


def scalar_output(y,v):
    z=y[:,None]+L*J
    return np.exp(-.5*y*y/v)/(L*np.exp(-.5*z*z/v).sum(axis=1))


def scalar_input(x,v):
    # Sum the positive pairs by separating their two first moments.
    z=x[:,None]+(J+.5)*L
    p=np.exp(-.5*z*z/v)
    p=p/p.sum(axis=1)[:,None]
    left,right=J<0,J>=0
    a=p[:,right].sum(axis=1)
    b=p[:,left].sum(axis=1)
    c=(p[:,right]*z[:,right]).sum(axis=1)
    d=(p[:,left]*z[:,left]).sum(axis=1)
    return (c*b-d*a)/v


def check(s):
    v=brentq(lambda v: output_moment(v)-s-1,s,s+1.1,xtol=1e-14)
    # Composite quadrature over neighboring periods of the two densities.
    grid=(u[:,None]+L*np.arange(-13,14)).ravel()
    mass=L*np.repeat(du,27)
    g=scalar_output(grid,v)
    f=scalar_input(grid,v)
    assert min(g.min(),f.min())>=0
    assert np.max(np.abs(np.array([mass@f,mass@g])-1))<1e-12
    assert abs(mass@(grid**2*f)-s)<2e-11
    assert abs(mass@(grid**2*g)-(s+1))<2e-11
    # A new set of observation points also checks off-center residues.
    y=np.array([-22.,-10.,-.5,.1,1.5,L,7.9,18.,31.])
    channel=scalar_input((y[:,None]-u).ravel(),v).reshape(len(y),-1)@du
    reference=scalar_output(y,v)
    assert np.max(np.abs(channel/reference-1))<5e-10
    cap=-mass@(g*np.log(L*g))
    adv=cap-np.log1p(s)/2
    limit=.5*np.log(np.pi*np.e/6)
    assert adv>0 and adv<limit+1e-12
    if s==4:
        assert 7.179463e-8<limit-adv<7.180975e-8
        assert abs(cap-.9812040927234)<1e-11
    print("power %2d   v %.11f   capacity %.10f   gain %.10f"%(s,v,cap,adv))


if __name__=="__main__":
    for s in (1,4,6,10):
        check(s)
