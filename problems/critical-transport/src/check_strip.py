"""Test a reflecting-walk prediction with the ordinary Ising spin transfer matrix."""
import math
import numpy as np
from strip_forecast import profiles,exit_fields

def spin(h):
    b=math.atanh(1/math.sqrt(3))
    s=2.*((np.arange(1<<h)[:,None]>>np.arange(h))&1)-1.
    rung=s[:,:-1]*s[:,1:]
    a=rung[:,1::2].sum(axis=1)/2
    c=rung[:,::2].sum(axis=1)/2
    m=np.exp(b*(s@s.T+a[:,None]+c[None,:]))
    u=np.ones(len(s))/math.sqrt(len(s))
    for j in range(400):
        v=m.T@u
        v/=np.linalg.norm(v)
        w=m@v
        z=np.linalg.norm(w)
        w/=z
        if np.max(abs(u-w))<5.e-16:break
        u=w
    else:raise RuntimeError("Perron vectors did not settle")
    m/=z
    assert np.max(abs(m.T@u-v))<1.e-13
    vec=u*s[:,0]
    for t in range(12*h+1):
        if (t-h)%2==0:yield t,vec@(s[:,-1]*(v if t%2 else u))
        vec=(m if t%2 else m.T)@vec

def main():
    maximum=0;mxg=0;count=0
    for h in range(1,9):
        t,g,x=profiles(h)
        for d,y in spin(h):
            assert t[d//2]==d
            maximum=max(maximum,abs(y-x[d//2]));count+=1
        print('h',h,'measured spin',list(spin(h))[0][1],'reflecting prediction',x[0])
        for k in np.arange(53)*math.pi/53:
            edges=np.array([2*math.cos(k) if i%2==0 else 1 for i in range(2*h-1)])
            L=3*np.eye(2*h)-np.diag(edges,1)-np.diag(edges,-1)
            for j,tgt in enumerate(exit_fields(h,np.array([k]))):
                if j:L[-1,-1]-=2/3+math.cos(2*k)/3
                a=np.linalg.inv(L)[0,-1]*(math.sqrt(3) if j else 1)
                mxg=max(mxg,abs(a-tgt[0]))
    print('spin pairs',count,'max difference',maximum,'direct walk checks',2*8*53,'max difference',mxg)
    assert maximum<4.e-13 and mxg<4.e-13
if __name__=='__main__':main()
