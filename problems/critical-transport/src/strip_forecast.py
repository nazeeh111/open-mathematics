"""Predictions before the infinite-strip polymer calculation. No table of walks is read.
One horizontal unit is half the port pitch. Width h means h rows of hexagonal zigzags.
"""
import sys,math,csv
import numpy as np
from scipy.special import polygamma

def exit_fields(h,k):
    # Determinant recurrence for a killed or a partially reflecting random walk.
    c=np.cos(k);q=np.sin(k)**2
    u=np.ones_like(k);v=5+4*q
    for _ in range(2,h+1):u,v=v,(4+4*q)*v-4*c*c*u
    z=(2*c)**h
    green=z/v
    # Odd principal minor. The second term changes the top boundary rule.
    a=np.zeros_like(k);b=3*np.ones_like(k)
    for _ in range(2,h+1):a,b=b,(4+4*q)*b-4*c*c*a
    magnetic=math.sqrt(3)*z/(v-(1-2*q/3)*b)
    return green,magnetic

def profiles(h,m=4096):
    t=np.arange(h%2,72*h+1,2)
    k=np.arange(m)*2*math.pi/m
    ans=[]
    for j,tilt in enumerate((1.3,.76)):
        # Shift to the lower half-plane to reduce cancellation in distant coefficients.
        a=tilt/(h+1)
        f=exit_fields(h,k-1j*a)[j]
        c=np.fft.fft(f)[t]/m*np.exp(-a*t)
        assert np.max(abs(c.imag))<5e-14 and np.min(c.real)>-5e-15
        ans.append(np.maximum(0,c.real))
    return t,*ans

def raw(h,m):
    t,g,s=profiles(h,m)
    r=t*t/(3*h*h)
    fac=np.where(t==0,1,2)
    assert abs(float(fac@g)-2/(3*h+2))<3e-13
    assert abs(float(fac@s)-math.sqrt(3))<2e-12
    for rule,v in [('blend',g**.25*s**.75),('walk',g**.625),('spin',s**1.25)]:
        w=fac*v
        yield rule,np.array([w.sum(),w@r,w@(r*r)])*np.array([1.,h*h,h**4])
def continuum():
    p=.75
    u2=float(2*polygamma(1,.625)/math.pi**2)
    u4=float(2*polygamma(3,.625)/math.pi**4)+3*u2**2
    v2=(1+p)/(1-p)*u2
    v4=((1+p)*(2+p)*(3+p)*u4-6*p*(1+p)**2*u2**2)/((1-p)*(2-p)*(3-p))
    return u2,u4,v2,v4
def calculate(m=4096):
    B={};I={};scales={}
    for h in range(1,17):
        for rule,v in raw(h,m):
            if h==1:
                scales[rule]=2*(math.sqrt(2)-1)/v[0]
                B[rule]={};I[rule]={}
            b=B[rule][h]=v*scales[rule]
            c=b.copy()
            for j in range(1,h):
                x=I[rule][j];y=B[rule][h-j]
                c-=np.array((x[0]*y[0],x[0]*y[1]+x[1]*y[0],
                        x[0]*y[2]+6*x[1]*y[1]+x[2]*y[0]))
            I[rule][h]=c
            yield h,rule,tuple(float(z) for z in (b[0],b[1]/(b[0]*h*h),b[2]/(b[0]*h**4),
                     c[0],c[1]/(c[0]*h*h),c[2]/(c[0]*h**4)))
if __name__=='__main__':
    rows=list(calculate())
    alt=list(calculate(8192))
    writer=csv.writer(sys.stdout,lineterminator='\n')
    writer.writerow('rows rule B U2 U4 I V2 V4'.split())
    err=0.
    for (h,rule,x),(k,r,y) in zip(rows,alt,strict=True):
        assert (h,rule)==(k,r)
        err=max(err,max(abs(a/b-1) for a,b in zip(x,y)))
        writer.writerow([h,rule,*[f'{t:.11g}' for t in x]])
    print('Grid doubling maximum relative change',err,file=sys.stderr)
    print('Continuum U2 U4 V2 V4',continuum(),file=sys.stderr)
