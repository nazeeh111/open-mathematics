"""Enclose the limiting response by integrating the reciprocal time equation.
All output intervals are proved with rational operations. Floats only propose
the bracket, which each side of the time inequality independently verifies.
"""
from fractions import Fraction as Q
from math import isqrt
from scipy.integrate import solve_ivp
from flow_discover import tables
import csv,json,sys
DEN=10**10
B=Q(8,5)
def time_bounds(u,v,end):
    # Integral of r/(2*(B+2*u*r-v*r^2)), 0 <= r <= end.
    # A local geometric expansion of the reciprocal with an explicit remainder.
    scale=10**24
    lo=hi=0
    intervals=[(Q(0),end)]
    while intervals:
        l,r=intervals.pop();c=(l+r)/2;h=(r-l)/2
        q=B+2*u*c-v*c*c
        assert q>0
        z=(abs(2*u-2*v*c)*h+abs(v)*h*h)/q
        if z>Q(1,12):
            assert h>Q(1,10**9)
            intervals.extend([(l,c),(c,r)])
            continue
        # Normalize the local variable to [-1,1] before multiplying polynomials.
        a=(2*v*c-2*u)*h/q;d=v*h*h/q
        coeff=[Q(1)]
        total=Q(0)
        for k in range(13):
            total+=sum((c if i%2==0 else h)*coeff[i]/(i+1+i%2) for i in range(len(coeff)))
            tmp=[Q(0)]*(len(coeff)+2)
            for i,m in enumerate(coeff):
                tmp[i+1]+=m*a;tmp[i+2]+=m*d
            coeff=tmp
        rem=c*z**13/(1-z)
        lo+=(scale*h*(total-rem)/q).__floor__()
        hi+=(scale*h*(total+rem)/q).__ceil__()
    return Q(lo,scale),Q(hi,scale)
def predict(u,v):
    rhs=lambda t,y:[4*(float(B)+2*float(u)*max(0.,y[0])**.5-v*y[0])]
    sol=solve_ivp(rhs,[0.,1.],[0.],method='DOP853',rtol=1.e-12,atol=1.e-14)
    assert sol.success
    mid=round(DEN*sol.y[0,-1]**(-.25))
    lo,hi=mid-3,mid+3
    # Time to reach the reciprocal fourth power decreases in this amplitude.
    assert time_bounds(u,v,Q(DEN,lo)**2)[0]>1
    assert time_bounds(u,v,Q(DEN,hi)**2)[1]<1
    return lo,hi
def main():
    gates=json.load(open('results/flow_laws.json'))['gates']
    assert all(gates[s]['degree']==5 and Q(gates[s]['coefficient'])==-B for s in ('three','six'))
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow('u4 v den lower upper'.split())
    for a in (-1,0,1):
        for v in (-1,0,1):
            for n in (256,4096,65536,1048576):
                for name in ('three','six'):
                    for q in tables(name,1+Q(v,n)):
                        assert q[0]==0 and q[-1]<1 and all(j<i for j,i in zip(q,q[1:]))
            out.writerow([a,v,DEN,*predict(Q(a,4),v)])
            sys.stdout.flush()
if __name__=='__main__':main()
