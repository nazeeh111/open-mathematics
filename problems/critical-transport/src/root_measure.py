"""Widest pieces from the measured polymer masses, for one or two copies.
Check both the protocol and the separate archived one-dimensional forecasts.
"""
from fractions import Fraction as F
from pathlib import Path
import csv,sys,hashlib
from math import isqrt
from root_predict import emit,up,Q
from arch_check import read
from neighbors import fmt

def masses():
    data=read('results/level_masses.csv')
    assert [int(t['height']) for t in data]==list(range(1,129))
    def endpoints(n,r):
        l=F(data[n-1]['B_lo'])**r*Q
        h=F(data[n-1]['B_hi'])**r*Q
        return l.numerator//l.denominator,up(h.numerator,h.denominator)
    return endpoints

def cdf(filename):
    data=read('results/'+filename+'.csv')
    rows={(int(v['rows']),int(v['copies']),int(v['maximum'])):(F(v['cdf_lo']),F(v['cdf_hi'])) for v in data}
    assert len(rows)==len(data)==488
    for (n,r,m),(l,h) in rows.items():
        assert 0<=l<=h<=1 and h-l<F(1,10**13)
        if m==0:assert l==h==0
        if m==n:assert l==h==1
        if m>0:assert rows[n,r,m-1][0]<=h
    return rows
def half(v):return 1-v[1],1-v[0]
def error(x,y):
    l=x[0]-y[1];h=x[1]-y[0]
    return max(l,-h,0),max(-l,h)
def pair(v):return [fmt(F(z),i,18) for i,z in enumerate(v)]
def score():
    X=cdf('root_forecasts')
    Y=cdf('root_measured')
    w=csv.writer(sys.stdout,lineterminator='\n')
    w.writerow(['rows','copies','target','at_height','forecast_lo','forecast_hi','polymer_lo','polymer_hi','error_lo','error_hi','limit','verdict'])
    def record(k,t,m,x,y,d):
        verdict='descriptive' if n!=128 else 'pass' if d[1]<F(t) else 'miss' if d[0]>=F(t) else 'unresolved'
        w.writerow([n,r,k,m,*pair(x),*pair(y),*pair(d),t,verdict])
    for n in (16,32,64,128):
        for r in (1,2):
            z=[error(X[n,r,j],Y[n,r,j]) for j in range(n+1)]
            j=max(range(n+1),key=lambda k:z[k][0])
            l=max(v[0] for v in z);h=max(v[1] for v in z)
            assert all(k==j or v[1]<l for k,v in enumerate(z))
            record('maximum_cdf','0.10',j,X[n,r,j],Y[n,r,j],(l,h))
            m=n//2
            x=half(X[n,r,m]);y=half(Y[n,r,m])
            record('above_half','0.06',m,x,y,error(x,y))
            if r==2:
                a=isqrt(2*Q*Q)-Q
                x=(F(a,Q),F(a+1,Q));record('continuum','0.06',m,x,y,error(x,y))
if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    for p in ['root_walk','root_forecasts']:
        for line in Path('results/'+p+'.sha256').read_text().splitlines():
            h,f=line.split(None,1);assert hashlib.sha256(Path(f).read_bytes()).hexdigest()==h
    if '--score' in sys.argv:score()
    else:emit(masses())
