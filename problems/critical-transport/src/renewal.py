"""Enclose a ratio of two lateral variances from height masses only.
The exact identities and the monotonicity input are given in the strip note.
"""
import csv,sys
from fractions import Fraction as F
def bound(z,rows):
    n=len(rows);assert n>=8
    def col(name,boundary):
        return [F(r[name+'_'+boundary]) for r in rows]
    def moment(values,r):
        return sum(t*z**j*j**r for j,t in enumerate(values,1))
    # B_h decreases with h. The remaining I_j have total mass at most the residual.
    a=col('B','lo');b=col('B','hi');c=col('I','lo');d=col('I','hi')
    assert all(x>=y for x,y in zip(b,a)) and all(x>=y for x,y in zip(d,c))
    m=n+1;p=1-z
    geo=[1/p,m/p+z/p**2,m*m/p+2*m*z/p**2+z*(1+z)/p**3]
    assert z*(F(m+1,m))**2<1
    mass=1-sum(c)
    assert 0<mass<1
    G=[(moment(a,i)+(i==0),moment(b,i)+(i==0)+b[-1]*z**m*geo[i]) for i in range(3)]
    I=[(moment(c,i),moment(d,i)+mass*m**i*z**m) for i in range(3)]
    L,H=G[0]
    a,b=G[1];j,k=G[2]
    g,h=I[0];p,q=I[1];r,s=I[2]
    assert 0<g<h<1 and 0<a<b and 0<p<q and 0<j<k and 0<r<s
    lo=max(1+2*p*p/((1-g)*s),j/(H*H*s),1/(1-2*a*a/(H*k)))
    hi=min(1+2*q*q/((1-h)*r),k/(L*L*r))
    if 2*b*b<L*j:hi=min(hi,1/(1-2*b*b/(L*j)))
    assert 1<lo<hi
    return lo,hi
def show(x,up):
    y=(x if not up else -x)*10**10
    n=y.numerator//y.denominator
    if up:n=-n
    return f'{n//10**10}.{n%10**10:010d}'
def main():
    if not __debug__:raise RuntimeError('need assertions')
    with open('results/strip_bounds.csv') as s:rows=list(csv.DictReader(s))
    assert [int(r['rows']) for r in rows]==list(range(1,17))
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow(['heights','discount','ratio_lo','ratio_hi'])
    for n in (12,16):
        for q in ('1/8','1/4','1/3','1/2','3/5','2/3','3/4','4/5'):
            a,b=bound(F(q),rows[:n])
            out.writerow([n,q,show(a,False),show(b,True)])
if __name__=='__main__':main()
