"""Integer enclosures of three limiting Laplace transforms via the smoothing equation.
Independent of the finite-size algorithm in stable.py. All interval products use
nonnegative numbers, and the final strings are rounded outwards."""
from math import isqrt
import json
D=10**335
M=32
K=360
P=180
def point(n):return n*D,n*D
zero=point(0);one=point(1)
def plus(x,y):return x[0]+y[0],x[1]+y[1]
def minus(x,y):return x[0]-y[1],x[1]-y[0]
def prod(x,y):
    assert x[0]>=0 and y[0]>=0
    return x[0]*y[0]//D,-((-x[1]*y[1])//D)
def quot(x,y):
    assert x[0]>=0 and y[0]>0
    return x[0]*D//y[1],-((-x[1]*D)//y[0])
def power(x,k):
    if not k:return one
    if k<0:return quot(one,power(x,-k))
    z=power(x,k//2)
    z=prod(z,z)
    return prod(x,z) if k%2 else z
def root(x,n):
    lo,hi=0,3*D
    while hi-lo>1:
        t=(hi+lo)//2
        if t**n<=x[0]*D**(n-1):lo=t
        else:hi=t
    while hi**n<x[1]*D**(n-1):hi+=1
    assert lo**n<=x[0]*D**(n-1) and hi**n>=x[1]*D**(n-1)
    return lo,hi
def show(x,places=38):
    def dec(y):
        F=10**places
        return str(y//F)+'.'+str(y%F).zfill(places)
    f=D//10**places
    return [dec(x[0]//f),dec(-((-x[1])//f))]
def log_mu(x):
    z=quot(minus(x,one),plus(x,one))
    assert 0<z[0]<z[1]<D//2
    term=z;s=zero;zz=prod(z,z)
    for k in range(320):
        s=plus(s,quot(term,point(2*k+1)))
        term=prod(term,zz)
    return prod(point(2),plus(s,(0,2*term[1])))
r=quot(minus(root(point(5),2),one),point(2))
p=minus(one,r);mu=plus(point(2),p)
a=root(mu,3)
b=power(a,-2)
h=quot(log_mu(mu),point(M))
def iterate(x):
    z=prod(prod(x,x),plus(r,prod(p,x)))
    return max(0,z[0]),min(D,z[1])
def small(t):
    # E W=1, E W^2<=2. The Laplace transform is between 1-t and 1-t+t^2.
    d=minus(one,t)
    return d[0],min(D,d[1]+prod(t,t)[1])
def laplace(t):
    v=small(quot(t,power(mu,155)))
    for _ in range(155):v=iterate(v)
    return v
def evaluate(more=False):
    step=a
    for _ in range(5):step=root(step,2)
    assert M==2**5
    # For r/M in [0,1), the log_mu grid starts at -K+r/M and ends before P+r/M.
    low=power(mu,-K)
    weight=power(a,2*K)
    tails=prod(point(10),power(a,-K))
    total=zero;phases={}
    for j in range(M):
        t=prod(low,power(step,3*j))
        w=quot(weight,power(step,2*j))
        f=small(t);partial=zero
        for _ in range(K+P):
            partial=plus(partial,prod(w,minus(one,f)))
            w=prod(w,b);f=iterate(f)
        val=plus(partial,(0,tails[1]))
        total=plus(total,val)
        if more and j in (M//4,3*M//4):phases["quarter"+str(j*4//M)]=prod(minus(one,b),val)
        if j in (0,M//2):phases['odd' if j else 'even']=prod(minus(one,b),val)
    # Shift the integration contour to +/-i in log space. For M=32, 2pi/h>6M
    # and e^6>400. The omitted Fourier modes have total magnitude <=8/(400^M-1).
    err=quot(point(8),point(400**M-1))[1]
    smoothed=prod(quot(point(2),point(3)),prod(h,total))
    phases['continuous']=plus(smoothed,(-err,err))
    if more:
        # p(V=0)=a/(1+a) so the weighted law has equal masses on the two phases.
        factor=quot(a,plus(one,a))
        phases["binary_0"]=prod(factor,plus(phases["even"],phases["odd"]))
        phases["binary_quarter"]=prod(factor,plus(phases["quarter1"],phases["quarter3"]))
        x,y=phases["binary_0"],phases["binary_quarter"]
        assert x[0]>y[1] or x[1]<y[0]
    outcomes={k:laplace(c) for k,c in phases.items()}
    assert outcomes['even'][1]<outcomes['odd'][0] or outcomes['odd'][1]<outcomes['even'][0]
    assert D*8745479378854//10**14<outcomes['continuous'][0]<=outcomes['continuous'][1]<D*8745479557204//10**14
    return {k:{'exponent':show(v),'limit':show(outcomes[k])} for k,v in phases.items()}
if __name__=='__main__':print(json.dumps(evaluate(True),indent=2))
