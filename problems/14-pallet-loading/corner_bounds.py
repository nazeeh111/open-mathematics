"""Exact necessary tests from uncovered-corners.tex, using normalized inputs.

A false flag excludes attainment of the area bound. A list without failed
flags never suffices to claim attainment. See verify_uncovered.py for replays.
"""
from fractions import Fraction as F
from math import gcd,isqrt


def _require(ok):
    if not ok:
        raise ValueError("outside the signed corner test")


def conditions(a,b,t,p,q,e=1,f=1):
    _require(all(type(z) is int for z in (a,b,t,p,q,e,f)))
    _require(min(a,b)>=3 and gcd(a,b)==1 and 1<=t<=min(a,b)-2)
    _require(min(p,q)>=0 and e in (-1,1) and f in (-1,1))
    s=1 if 2*pow(b,-1,a)<a else -1
    h=s*pow(b,-1,a)%a
    l=-s*pow(a,-1,b)%b
    _require(b*h-a*l==s and a>2*h and b>2*l)
    U=F(b-l,l)
    V=F(a-h,h)
    m=t*h//a
    _require(m==t*l//b)
    delta=(e<0)+(f<0)
    x=b*(p+delta)+f*(t*l%b)
    y=a*(q+delta)+e*(t*h%a)
    X=x+e*l;Y=y+f*h
    W=a*X+s*e;H=b*Y-s*f
    _require(W*H%(a*b)==t)
    D=max(0,m-e*(q+delta),m-f*(p+delta))
    B=D-m+e*(q+delta);C=D-m+f*(p+delta)
    X0=F(x,l);Y0=F(y,h)
    pi=p+(e<0);chi=q+(f<0)
    _require(pi==x//b and chi==y//a)
    R=min(1+(x-b)//(b-l),1+(y-a)//(a-h))
    K=(b-2*l)*(a-2*h)
    J=l*h
    P=a*b
    result=dict(a=a,b=b,t=t,m=m,p=p,q=q,h=h,l=l,W=W,H=H,N=W*H//P,D0=D,B0=B,C0=C)
    flags={}
    result['flags']=flags
    if not D:return result
    if min(x-b,y-a)<0:
        flags['empty']=False
        return result
    c=(D+R-1)//R
    v=max(1+isqrt(4*D-1),2*c)
    flags['volume']=D*P<=x*y+t*J
    flags['bins']=D<=min((1+(x-b)//(b-l))*chi,(1+(y-a)//(a-h))*pi)
    flags['oct']=D*(P-2*J)<=x*y
    if K>=J:
        fork=D*(P-J)+J+(c-1)*min(J,K-J)
    else:
        fork=2*D*(b-l)*(a-h)+K+v*(J-K)
    flags['fork']=fork<=x*y
    T=(U+V)**2/2
    Z=((X0-(V-1 if e==1 else 2))*(Y0-(U-1 if f==1 else 2))
       +(e<0)*chi*(V+1)**2/2+(f<0)*pi*(U+1)**2/2)
    flags['diamonds']=T*D<=(X0+V-1)*(Y0+U-1)+V*(V-1)*B+U*(U-1)*C
    flags['cap']=T*D<=Z+V*(V-1)*B+U*(U-1)*C
    flags['mixed']=T*D<=Z+(V-1)**2*B+(U-1)**2*C
    E=Z+(V-1)**2*B+(U-1)**2*C-T*D
    gamma=T-(V-1)**2-(U-1)**2
    if min(l,h)>=2:
        _require(U//1==V//1 and abs(U-V)<=F(1,6))
        z=min(U%1,V%1,1-U%1,1-V%1)
        L=2-abs(U-V)
        R=(U+V)/2
        G=z*(R-abs(U-V)/2-z/2)-(max(F(0),R-L+z)**2-max(F(0),R-L)**2)/2
        _require(0<z<=F(1,2) and 2*abs(U-V)<=z)
        _require(L+z<=min(U+1,V+1) and gamma>3*G>0)
        _require(isinstance(G,F) and G<=R/2)
        Ex=(e<0)*chi+2*(f<0)*pi
        Ey=2*(e<0)*chi+(f<0)*pi
        D1=D-2*B-2*C
        flags['corners']=E>=(max(D1-Ex,0)+max(D1-Ey,0))*G/2

    def profile(u,v,x0,y0,e,f,B,C):
        W0=x0+e
        wy=u-1 if f>0 else 2
        kappa=abs(u-v)+max(e*(u-v),F(0))
        if e>0:
            start=max(F(0),(v-u)/2)
            available=(W0-max(u,2*min(u,v)))/2-start
            weight,mixed=v+1,B
            width,alpha=F(1),F(2)
        else:
            start=(u+1)/2
            available=W0/2-start
            weight,mixed=u+1,C
            width,alpha=u,(u+1 if W0>=2*u else F(0))
        if available<=0:return True
        rate=y0-wy-weight*mixed-kappa*D-2*e*f*start
        cutoff=max(F(0),width-start)
        def taper(length):
            return alpha/width*(cutoff**2-max(F(0),cutoff-length)**2)
        d=weight+kappa
        lengths=[F(0),available,cutoff,gamma/(2*d),
                 (gamma+taper(cutoff))/(2*d),rate/(2*e*f)]
        for length in lengths:
            if not 0<=length<=available:continue
            saving=taper(length)
            if gamma+saving<2*length*d:continue
            if E<2*length*(rate-e*f*length)+saving*mixed:return False
        return True
    flags['vertical strips']=profile(U,V,X0,Y0,e,f,B,C)
    flags['horizontal strips']=profile(V,U,Y0,X0,f,e,C,B)
    return result
