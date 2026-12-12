"""Discover with floating point. Verify by integer inequalities on witnesses."""
from pathlib import Path
import json
import sys
from bisect import bisect_right

D=10**24

def up(v):
    return (v+D-1)//D

def power(a,b,ceil):
    r=D
    while b:
        if b%2:
            r=ceil(r*a)
        a=ceil(a*a)
        b//=2
    return r

def floor(v):
    return v//D

def check(n, q, tangents, p, z, c, lower):
    m=n-2
    assert all(type(x) is int and 0<=x<=D for x in q+tangents+p+z+[c,lower])
    assert len(tangents)==len(q)==len(p)==len(z)==2*m and 0<c and 0<lower
    assert p==sorted(p)
    # p are probability endpoints of the proposed beta partition.
    a,b=D,0
    terms=[]
    for i in reversed(range(m)):
        terms.append((q[m+i],a))
        b+=floor(a*q[m+i])
        a=floor(a*(D-q[m+i]))
        terms.append((q[i],b))
        b=floor(b*(D-q[i]))
    slope=sum(w for _,w in terms)+2*a+b
    assert slope>=lower*n
    base=0
    cuts=sorted(terms)
    for (x,w),t,(end,_) in zip(cuts,tangents,cuts[1:]+[(D,0)]):
        base+=x*w
        slope-=w
        # A line base/D² + slope/D * u dominates lower/D times
        # the tangent to B_n at t/D if it does so at x/D and end/D.
        l=power(D-t,n-2,floor)
        h=power(D-t,n-2,up)
        value=2*D**3-(2*D+(n-2)*t)*(D-t)*l
        deriv=n*(D+(n-2)*t)
        for u in (x,end):
            assert (base+slope*u)*D**2>=lower*(value+(u-t)*deriv*(l if u<t else h)),(n,u,t)
    # Body values z (allow inversions) with masses from p. Escape c/D.
    atoms=sorted((v,r-l) for v,l,r in zip(z,[0]+p,p))
    heights=[v for v,w in atoms]
    mass=[0];moment=[0]
    for v,w in reversed(atoms):
        mass.append(mass[-1]+w)
        moment.append(moment[-1]+v*w)
    def gain(d):
        j=len(z)-bisect_right(heights,d)
        return c+up(moment[j]-d*mass[j])
    x=y=0
    for _ in range(n):
        x,y=x+gain(x),y+gain(y-x)
    prophet=n*c*D**3
    for i,(v,l) in enumerate(zip(heights,[0]+heights)):
        t=mass[len(z)-i]
        prophet+=(v-l)*(2*D**3-(2*D+(n-2)*t)*(D-t)*power(D-t,n-2,up))
    return (y*D**4+prophet-1)//prophet

def solve(n):
    import numpy as np
    from scipy.special import betaincinv, betainc
    H=np.array(json.loads(Path(__file__).with_name('witness.json').read_text())['H'])/1e9
    m=n-2
    rates=np.arange(len(H))/40
    v=np.zeros((n+1,2))
    for i in range(n):
        v[i+1]=v[i]+np.max(H-(v[i]-[0,v[i,0]])[:,None]*rates,axis=1)/n
    d=np.array([v[1:n-1,0],v[2:n,1]-v[2:n,0]])
    def visits(q):
        a,b=1,0
        w=np.empty_like(q)
        for i in reversed(range(m)):
            w[1,i]=a
            b+=a*q[1,i]
            a*=1-q[1,i]
            w[0,i]=b
            b*=1-q[0,i]
        return w,b+2*a
    w,f=visits(np.ones_like(d)/n)
    def ints(x):
        return [round(float(t)*D) for t in x]
    for it in range(6):
        order=np.argsort(-d.ravel())
        for _ in range(60):
            r=(w.sum()+f)/n
            p=betaincinv(2,m,np.cumsum(w.ravel()[order])/(r*n))
            g=betainc(3,m,p)
            q=w.copy()
            q.ravel()[order]=2*r*np.diff(np.r_[0,g])/w.ravel()[order]
            w1,f1=visits(q)
            err=np.max(abs(w-w1))
            w,f=w1,f1
            if err<2e-13:break
        width=np.diff(np.r_[0,p])
        t=np.empty_like(d)
        t.ravel()[order]=p
        for _ in range(45):
            x=np.empty_like(d)
            x.ravel()[order]=(width*d.ravel()[order]).cumsum()+.25/n
            mu=x.ravel()[order[-1]]
            out=np.empty_like(d)
            V=mu
            for j in range(m):
                out[0,j]=V
                V+=x[0,j]-t[0,j]*V
            v=2*mu
            for j in range(m):
                out[1,j]=v-(out[0,j+1] if j<m-1 else V)
                v+=x[1,j]-t[1,j]*out[1,j]
            d=out
        if np.all(np.diff(d.ravel()[order])<=0): break
    # q need not respect the partition order. Supply tangencies for
    # cumulative visits sorted by actual acceptance probability.
    qq=ints(q.ravel())
    idx=sorted(range(2*m),key=qq.__getitem__)
    L=round((r-.035/n**2)*D)
    tangents=betaincinv(2,m,np.cumsum(w.ravel()[idx])/(r*n))
    return qq,ints(tangents),ints(p),ints(d.ravel()[order]),round(.25/n*D),L

def main():
    if not __debug__:raise SystemExit("Run without -O")
    start,end=map(int,sys.argv[1:3])
    if not 3 <= start <= end:
        raise SystemExit("Use 3 <= start <= end. The value at two draws is exactly one.")
    previous=None
    for n in range(start,end+1):
        args=solve(n)
        upper=check(n,*args)
        lower=args[-1]
        assert lower<=upper
        print(n,lower,upper,flush=True)
        if previous is not None: assert upper<previous
        previous=lower

if __name__=='__main__':
    main()
