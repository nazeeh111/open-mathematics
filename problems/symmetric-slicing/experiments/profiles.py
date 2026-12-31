"""Floating-point adversarial tests of the radial calculations. Requires SciPy."""
from math import exp, expm1, log, lgamma, inf
from fractions import Fraction as F
import numpy as np
from scipy.optimize import brentq
from scipy.special import gammaincc
from numpy.polynomial.legendre import leggauss

# Radius r = b+t on the tail of a unit-slope log profile. Integrate
# directly on a finite cap by Gauss-Legendre and retain the plateau atom.
nodes, weights = leggauss(112)


def finite(d, beta, p, b, u):
    t = (nodes+1)*(u/2)
    r = b+t
    v = d*(u/2)*weights*r**(d-1)
    tail = v*np.exp(-t)
    tailp = v*np.exp(-p*t)
    Z, Zp = b**d+tail.sum(), b**d+tailp.sum()
    M = (d/(d+beta)*b**(d+beta)+tail@r**beta)/Z
    m, mp = tail@t/Z, tailp@t/Zp
    cov = tail@(r**beta*t)/Z-M*m
    L = Z/Zp
    tau = L*exp(-(p-1)*u)
    v1 = p*(m-mp)/(p-1)
    x = (1-tau)/(p-1)
    j = p*(L-1)/(p-1)
    P = b**d/Z
    Y, Yp = u-m, u-mp
    A = (p-1)*x+beta*(1+x)/d
    h = d*(b+u)**(d-1)*exp(-u)/Z
    R = b+u
    station = (1+x)-d/beta*(R**beta/M-1)
    slope = h*station
    curv = tau*Y-A*v1+b*P*(tau-A*j)
    assert abs(v1-(d-R*h*(1+x)-b*P*j)) < 2e-9*(1+d)
    assert abs(R-(d-R*h+b*P+Y)) < 2e-10*(1+d+b+u)
    vp = tailp@(t-mp)**2/Zp+P*L*mp**2
    assert v1<=j*Y+1e-9 and p*tau*v1*Yp<=x*p*p*vp+1e-9
    obj = log(Z)+log(L)/(p-1)-d/beta*log(M*(d+beta)/d)
    return obj,station,slope,curv,h,v1-d*cov/(beta*M)


def logA(k,b):
    return b+lgamma(k+1)+log(gammaincc(k+1,b))


def infinite(d,beta,p,b):
    z0=logA(d,b)
    z1=logA(d+beta,b)
    P=exp(d*log(b)-z0)
    Q=exp(beta*log(b)+z0-z1)
    H=1-P
    z=d*(1-Q)/beta
    J=P*z
    eta=d/b-H
    D=H-J
    a=D+eta
    g=Q*a
    B=(d+beta)*eta**2-D*(H+D+(2-beta)*eta)
    assert B>0 and D>0 and eta>0
    if p==1:
        j=d-b*H
        h=z0+j
    else:
        power=d*log(p)+z0-logA(d,p*b)
        j=p*expm1(power)/(p-1)
        h=z0+power/(p-1)
    obj=h-d/beta*(z1-z0)
    derivative=((beta-1)*a*a-J**2-2*J*D-(2-beta)*J*eta+
                (d+beta)*J*eta**2/D)/(d*a)
    return obj,z-j,g/D,derivative


def endpoint(d,beta,p):
    A=lgamma(d+1)+d-d/beta*(lgamma(d+beta+1)-lgamma(d+1))
    return min(0,A-d*(1-log(p)/(p-1) if p!=1 else 0))


def exact_ratio(d,beta,b):
    # Avoid a false rejection at beta=1, d=11, b close to zero.
    # The change in the exact ratio can be much smaller than one ulp.
    z=F(1)
    for i in range(1,d+beta+1):
        z=b**i+i*z
        if i==d:
            Z=z
    P=b**d/Z
    Q=b**beta*Z/z
    H=1-P
    J=P*d*(1-Q)/beta
    eta=d/b-H
    D=H-J
    a=D+eta
    assert D>0 and eta>0
    assert (d+beta)*eta**2>D*(H+D+(2-beta)*eta)
    u=(beta-1)*a*a-J**2-2*J*D-(2-beta)*J*eta+(d+beta)*J*eta**2/D
    assert u>0
    if d==beta==b==1:
        assert u==F(39,100) and u+J*eta==F(54,100)
    return Q*a/D


def check():
    roots=caps=plateaux=exact=0
    mesh=sorted({F(int(round(b*10**6)),10**6) for b in np.geomspace(.04,50,85)} | {F(1)})
    for d in (1,2,3,6,11):
        for beta in (1,2,3,4,8,12):
            previous=F(0)
            for b in mesh:
                r=exact_ratio(d,beta,b)
                assert r>previous
                previous=r
                exact+=1
    largest=0
    for d in (1,2,3,6,11):
        for beta in (1.,1.25,1.8,2.,2.9,4.,8.,12.):
            for p in (1.,1.05,1.3,2.,5.):
                floor=endpoint(d,beta,p)
                prev=-inf
                signs=[]
                for b in np.geomspace(.04,50,85):
                    obj,w,ratio,der=infinite(d,beta,p,b)
                    assert ratio+2e-10>prev and obj>floor-1e-9 and der>0, (d,beta,p,b,ratio,prev,obj,floor,der)
                    prev=ratio
                    signs.append(w>0)
                    plateaux+=1
                    if .2<b<15:
                        h=1e-4*b
                        low=infinite(d,beta,p,b-h)[2]
                        high=infinite(d,beta,p,b+h)[2]
                        num=(log(high)-log(low))/(2*h)
                        assert abs(der-num)<3e-5*(1+der)
                assert signs==sorted(signs),(d,beta,p,signs)
                if p==1:
                    continue
                for b in (0.,.2,1.,4.,12.):
                    for u in (.08,.5,1.,2.,5.,10.,22.):
                        obj,st,slope,_,_,_=finite(d,beta,p,b,u)
                        assert obj>floor-1e-8
                        h=1e-4*u
                        num=(finite(d,beta,p,b,u+h)[0]-finite(d,beta,p,b,u-h)[0])/(2*h)
                        assert abs(num-slope)<2e-6*(1+abs(slope))
                        caps+=1
                    # Find genuine stationary endpoints. The two second
                    # variation identities must agree after rescaling.
                    stationary=lambda u:finite(d,beta,p,b,u)[1]
                    if stationary(.1)*stationary(35)<0:
                        u=brentq(stationary,.1,35)
                        _,st,_,curv,den,residual=finite(d,beta,p,b,u)
                        h=1e-4*u
                        num=(stationary(u+h)-stationary(u-h))*(u+b)/(2*h)
                        assert abs(num-curv)<2e-5*(1+abs(curv))
                        if b==0:
                            assert abs(residual)<1e-7 and curv<0
                        roots+=1
                        largest=max(largest,abs(num-curv)/(1+abs(curv)))
    ratio=infinite(1,1.,2.,1.)[3]
    assert abs(.7*ratio-.39)<1e-12  # Dropping the mixed term gives 0.54.
    assert abs(.7*ratio-.54)>.14
    print("exact positive ratio and derivative checks",exact)
    print("uncapped profiles",plateaux,"finite caps",caps,"stationary endpoints",roots)
    print("maximum scaled curvature discrepancy below 0.00002",largest<2e-5)
    print("derivative at d = beta = b = 1 agrees with 39/100 and rejects 54/100")


if __name__=="__main__":
    check()
