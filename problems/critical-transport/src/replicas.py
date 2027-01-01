"""Common separators of independent bridges. Outward rational bounds throughout.
First-hit weights are checked against a second decomposition by the preceding cut.
"""
import csv,hashlib,sys
from pathlib import Path
from fractions import Fraction as F
from arch_check import read
from angle_score import limits
from neighbors import fmt
from intervals import D
Q=10**48

def low(z):return (z*Q).numerator//(z*Q).denominator
def high(z):return -low(-z)
def convolution(L,H,j,until):
    return sum(L[i]*H[j-i] for i in range(until,j+1))

def first(l,h,a):
    m=[(u+v)//2 for u,v in zip(l,h)]
    u=[0]*a;err=0
    for j in range(a,len(m)):
        x=Q*m[j]-sum(u[i]*m[j-i] for i in range(a,j))
        u.append((x+Q//2)//Q)
        assert u[-1]>0
        err=max(err,convolution(u,h,j,a)-Q*l[j],Q*h[j]-convolution(u,l,j,a))
    radius=(2*err+Q-1)//Q
    L=[0]*a+[max(0,v-radius) for v in u[a:]]
    H=[0]*a+[v+radius for v in u[a:]]
    assert all(0<=x<=y<=Q for x,y in zip(L,H)) and sum(L)<=Q
    return L,H

def pair(x):return [fmt(v,i,16) for i,v in enumerate(x)]
def div(x,y):return x[0]/y[1],x[1]/y[0]
def mul(x,c):return x[0]*c,x[1]*c
def prod(x,y):return x[0]*y[0],x[1]*y[1]
def logint(x):
    # log x = 2 atanh((x-1)/(x+1)), x=2,3
    z=F(x-1,x+1)
    w=sum(2*z**i/i for i in range(1,119,2))
    return w,w+2*z**119/(119*(1-z*z))
def measure(n,r,L,H):
    a=n//4;b=3*a
    l=[Q]+[low(x**r) for x in L[:n]]
    h=[Q]+[high(x**r) for x in H[:n]]
    R,S=first(l,h,1)
    P,V=first(l,h,a)
    # Independent last common level before the target interval.
    for j in range(a,n+1):
        t=sum(l[i]*R[j-i] for i in range(a))
        u=sum(h[i]*S[j-i] for i in range(a))
        assert max(t,P[j]*Q)<=min(u,V[j]*Q)
    def side(A,C,y):
        den=Q*y[n]
        total=sum(A[i]*A[n-i] for i in range(1,n))
        mid=sum(A[i]*A[n-i] for i in range(a,b+1))
        success=sum(C[i]*A[n-i] for i in range(a,b+1))
        repeated=sum(convolution(C,A,i,a)*A[n-i] for i in range(a,b+1))
        return F(total,den),F(mid,den),F(success,den),F(repeated,Q*den)
    total,mid,prob,check=zip(side(l,P,h),side(h,V,l))
    assert max(mid[0],check[0])<=min(mid[1],check[1])
    assert 0<prob[0]<=prob[1]<1 and mid[0]>=prob[1]
    out=total,mid,prob,div(mid,prob)
    assert max(h-l for l,h in out)<F(1,10**15)
    return out
def predictions(data,out):
    b=limits()[1]**4
    q=(F(b.l,D),F(b.h,D))
    l2=logint(2);l3=logint(3);l128=mul(l2,7)
    total,m,p,u=data[128,4];t=data[64,4][0]
    cases=[('middle_mean',m,prod(q,mul(l3,2)),5),
           ('total_gain',(total[0]-t[1],total[1]-t[0]),prod(q,mul(l2,2)),5),
           ('middle_hit',p,div(mul(l3,2),l128),25),
           ('mean_given_hit',u,prod(q,l128),25)]
    out.writerow(['event','forecast_lo','forecast_hi','value_lo','value_hi','relative_error_lo','relative_error_hi','tolerance_percent','verdict'])
    for key,y,x,k in cases:
        a,b=div(y,x);a-=1;b-=1
        err=F(k,100)
        outcome='pass' if max(-a,b)<err else 'miss' if a>=err or b<=-err else 'unresolved'
        out.writerow([key,*pair(x),*pair(y),*pair((a,b)),k,outcome])
def main():
    if not __debug__:raise RuntimeError('assertions required')
    for line in Path('results/replicas.sha256').read_text().splitlines():
        h,p=line.split(None,1);assert hashlib.sha256(Path(p).read_bytes()).hexdigest()==h
    rows=read('results/level_masses.csv')
    assert [int(z['height']) for z in rows]==list(range(1,129))
    L=[F(r['B_lo']) for r in rows];H=[F(r['B_hi']) for r in rows]
    d={(n,r):measure(n,r,L,H) for n in [16,32,64,128] for r in range(1,10)}
    out=csv.writer(sys.stdout,lineterminator='\n')
    if '--score' in sys.argv:predictions(d,out);return
    out.writerow(['rows','copies',*[s+'_'+k for s in ('total','middle','hit','conditional') for k in ('lo','hi')]])
    for key,values in d.items():out.writerow([*key,*[v for y in values for v in pair(y)]])
if __name__=='__main__':main()
