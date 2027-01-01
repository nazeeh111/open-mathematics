"""Certified height observables from crossing masses, with no path enumeration.
Bound a formal inverse by its computed residual and positivity of irreducibles.
"""
from fractions import Fraction as F
import csv,sys
from arch_poly import fmt
from arch_check import read
from levels_score import exact
Q=10**35

def ceildiv(a,b):return -((-a)//b)
def inverse(data):
    lower=[Q]+[exact(r['B_lo'],Q) for r in data]
    upper=[Q]+[exact(r['B_hi'],Q) for r in data]
    a=[(x+y)//2 for x,y in zip(lower,upper,strict=True)]
    approx=[0];d=0
    for j in range(1,len(a)):
        assert j==int(data[j-1]['height'])
        q=Q*a[j]-sum(approx[k]*a[j-k] for k in range(1,j))
        approx.append((q+Q//2)//Q)
        assert approx[-1]>0
        r=Q*lower[j]-sum(approx[k]*upper[j-k] for k in range(1,j+1))
        s=Q*upper[j]-sum(approx[k]*lower[j-k] for k in range(1,j+1))
        d=max(d,abs(r),abs(s))
    err=ceildiv(2*d,Q)
    l=[0]+[x-err for x in approx[1:]]
    h=[0]+[x+err for x in approx[1:]]
    assert min(l[1:])>0 and sum(h)<Q
    assert err<10**16
    return (lower,l),(upper,h)

def marked(B,I):
    def con(x,y,n):return sum(x[j]*y[n-j] for j in range(n+1))
    B2=[con(B,B,n) for n in range(len(B))]
    for n in range(1,len(B)):
        # Sum over the location and length of one marked piece (units Q^3).
        u=[I[j]*B2[n-j] for j in range(1,n+1)]
        yield I[n],sum(u),*[sum((j+1)**k*v for j,v in enumerate(u)) for k in (1,2,3,4)]
def convert(x,d,up):
    return fmt(F(x,d),up,17)
def main():
    if not __debug__:raise RuntimeError('need assertions')
    data=read('results/level_masses.csv');assert len(data)==128
    (b,i),(c,j)=inverse(data)
    old=read('results/cut_heights.csv')
    w=csv.writer(sys.stdout,lineterminator='\n')
    w.writerow(['rows',*[k+'_'+t for k in ('I','pieces','one','two','three','four') for t in ('lo','hi')]])
    for n,(a,z) in enumerate(zip(marked(b,i),marked(c,j),strict=True),1):
        vals=[n]
        for k,(l,h) in enumerate(zip(a,z,strict=True)):
            dl,dh=(Q,Q) if k==0 else (Q**2*c[n]*n**(k-1),Q**2*b[n]*n**(k-1))
            assert F(l,dl)<=F(h,dh)
            if k==2:assert l<=dl and h>=dh
            if k>0 and n<=len(old):
                key=('pieces','one','two','three','four')[k-1]
                assert F(old[n-1][key+'_lo'])<=F(l,dl)<=F(h,dh)<=F(old[n-1][key+'_hi'])
            if k==1:
                u=F(sum(x*y for x,y in zip(b[:n+1],reversed(b[:n+1]))),Q*c[n])-1
                v=F(sum(x*y for x,y in zip(c[:n+1],reversed(c[:n+1]))),Q*b[n])-1
                assert max(u,F(l,dl))<=min(v,F(h,dh))
            vals.extend((convert(l,dl,False),convert(h,dh,True)))
        w.writerow(vals)
if __name__=='__main__':main()
