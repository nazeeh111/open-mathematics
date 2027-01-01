"""Predict which pairs of random horizontal levels are both crossed just once.
The inputs are the two exact strip resolvents alone. No polymer tables or calibration.
"""
import numpy as np
import csv,sys,math

names=('blend','walk','magnet','total','power')
def masses(h,L):
    # Fold the inversion onto one frequency period of length pi.
    k=np.arange(-L//2,L//2)*math.pi/L
    out=[]
    for index,alpha in enumerate([1.25,.74]):
        z=k-1j*alpha/(h+1);c=np.cos(z);s=np.sin(z)**2
        D=np.sqrt(3+s)*np.sin(z)
        # The reciprocal characteristic function uses cosh(theta)=(1+s)/c
        # and sinh(theta)=D/c. Work with the decaying exponential in each half.
        sign=np.where(k>=0,1.,-1.)
        e=(1+s+sign*D)/c
        w=e**(-h)
        f=2*w/(1+w*w+sign*(1-w*w)*((1.5+s) if index==0 else 2*s)/D)
        if index==1:f*=math.sqrt(3)
        q=h%2
        t=np.arange(q,64*h+1,2)
        assert len(t)<L
        a=np.fft.fft(np.fft.ifftshift(f*np.exp(-1j*k*q)))[:len(t)]/L*np.exp(-alpha*t/(h+1))
        assert np.max(abs(a.imag))<3e-13 and np.min(a.real)>-1e-14
        out.append(np.maximum(0,a.real))
    g,m=out;d=np.where(t==0,1.,2.)
    assert abs((d@g)*(3*h+2)/2-1)<3e-11
    assert abs((d@m)/math.sqrt(3)-1)<3e-11
    return np.array([d@(g**.25*m**.75),d@(g**.625),d@(m**1.25),
                     (2/(3*h+2))**.25*3**.375,h**(-.25)])
def all_masses(count):
    q=[np.zeros(5)];err=0.
    for h in range(1,count+1):
        l=1<<(160*h).bit_length()
        a=masses(h,l)
        b=masses(h,l*2)
        err=max(err,float(np.max(abs(a/b-1))))
        q.append(b)
    print('Doubling grid worst change',err,file=sys.stderr)
    assert err<5e-10
    return np.array(q)
def pairs(N,m):
    x,y=np.triu_indices(N-1,k=1);x+=1;y+=1
    v=m[x]*m[y-x]*m[N-y]
    return x,y,v/v.sum(axis=0)
def main():
    if not __debug__:raise RuntimeError('need assertions')
    if len(sys.argv)==1:
        out=csv.writer(sys.stdout,lineterminator='\n')
        out.writerow(['height',*names])
        for i,row in enumerate(all_masses(128)[1:],1):
            out.writerow([i,*[format(x,'.14g') for x in row]])
    else:
        with open(sys.argv[1]) as f:rows=list(csv.DictReader(f))
        assert [int(q['height']) for q in rows]==list(range(1,129))
        M=np.array([[0.]*len(names)]+[[float(q[k]) for k in names] for q in rows])
        out=csv.writer(sys.stdout,lineterminator='\n')
        out.writerow(['height','lower','upper',*names])
        for N in [32,64,128]:
            i,j,p=pairs(N,M)
            event=(i<=N//4)&(j>=3*N//4)
            print('height',N,'number of outcomes',len(i),'outer quarters',p[event].sum(axis=0),file=sys.stderr)
            for a,b,v in zip(i,j,p,strict=True):
                out.writerow([N,a,b,*[format(x,'.14g') for x in v]])
if __name__=='__main__':main()
