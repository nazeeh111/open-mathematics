"""Infer a layered magnet from two normalized walk laws and predict unseen responses.
The program reads only the eleven rational Fourier samples. No spin sums.
"""
from fractions import Fraction as Q
import math,numpy as np,sys,csv
from pathlib import Path

def mix(a,b,t=1):
    n=max(len(a),len(b))
    v=[(a[j] if j<len(a) else 0)+t*(b[j] if j<len(b) else 0) for j in range(n)]
    while len(v)>1 and not v[-1]:v.pop()
    return v
def mul1(a,x,y):return mix([x*t for t in a],[0]+[y*t for t in a])
def interpolate(samples):
    p=[Q(0)]
    for z,r in samples:
        v=[r]
        for k,s in samples:
            if k!=z:v=mul1(v,-k/(z-k),1/(z-k))
        p=mix(p,v)
    return p
def infer(file='results/layer_readings.csv'):
    with open(file) as f:rows=list(csv.DictReader(f))
    polys={}
    for n in (5,6):
        data=[(Q(0),Q(1))]
        for r in rows:
            if int(r['levels'])==n:
                c=Q(r['cosine'])
                data.append((1-c*c,c**n/Q(r['reading'])))
        polys[n]=interpolate(data)
        assert len(data)==n+1 and len(polys[n])==n+1
    D=[];V=[]
    for j in range(6,1,-1):
        f,g=polys[j],polys[j-1]
        d=sum(f)/sum(g)-1
        rem=mix(f,mul1(g,1,d),-1)
        assert sum(rem)==0 and len(rem)==j+1
        q=[sum(rem[:k]) for k in range(1,j+1)]
        rate=q[-1]/g[-1]
        assert 0<rate<d
        D.append(d);V.append(rate/d)
        polys[j-2]=mix(g,q,-1/rate)
        assert len(polys[j-2])==j-1 and polys[j-2][0]==1
    D.append(polys[1][1])
    assert polys[0]==[Q(1)] and min(D)>0
    return D[::-1],V[::-1]
def targets(D,V):
    yield 'original',D,V
    yield 'shuffle',[D[i-1] for i in (4,1,6,2,5,3)],[V[i-1] for i in (3,4,2,5,1)]
    yield 'weak',D,V[:2]+[V[2]/4]+V[3:]
    yield 'insert',D[:4]+[D[3]]+D[4:],V[:3]+[V[1]]+V[3:]
def make(D,V,N):
    h=len(D);k=np.arange(N)*2*np.pi/N
    s=np.sin(k)**2
    f=np.ones_like(s);g=f.copy()
    for j,a in enumerate(D):
        b=float(a*V[j-1]) if j else 0.
        f,g=(1+float(a)*s)*f+b*(1-s)*(f-g),f
    mass=math.sqrt(float(math.prod(D)*math.prod(V)))
    a=np.fft.fft(mass*np.cos(k)**h/f)/N
    assert np.max(abs(a.imag))<1.e-13
    for t in range(h%2,h%2+18,2):
        y=a.real
        yield t,y[t],y[t]**2-y[t-2]*y[t+2]
def main():
    D,V=infer()
    print('Recovered squared parameters',*D,'and',*V,file=sys.stderr)
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow('case rows offset spin connected'.split())
    err=0
    for name,d,v in targets(D,V):
        for (t,x,y),(u,p,q) in zip(make(d,v,4096),make(d,v,8192),strict=True):
            assert t==u and x>0 and y>0
            err=max(err,abs(x-p),abs(y-q))
            out.writerow([name,len(d),t,f'{x:.14g}',f'{y:.14g}'])
    print('Grid comparison absolute difference',err,file=sys.stderr)
if __name__=='__main__':main()
