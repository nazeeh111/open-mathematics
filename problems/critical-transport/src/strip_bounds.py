"""Rational back end for the positive strip transfer and its two infinite tails.
All input numbers are read back as the binary64 numbers printed by the transfer.
The measured moment enclosures use the floating-point hypotheses in the paper.
"""
from fractions import Fraction as F
import csv,sys,math
from pathlib import Path

NAMES='B U2 U4 I V2 V4'.split()
UNIT=(F(1),F(0),F(0))
ZERO=(F(0),)*3

def times(x,y):
    a,b,c=x;d,e,f=y
    return a*d,a*e+b*d,a*f+6*b*e+c*d
def add(x,y):return tuple(a+b for a,b in zip(x,y))
def neg(x):return tuple(-a for a in x)
def absolute(x):return tuple(abs(a) for a in x)
def conv(a,b,h,j=0):
    r=ZERO
    for k in range(j,h+1):r=add(r,times(a[k],b[h-k]))
    return r
def binary(v):return F(float(v))
def ceil(x):return -(-x.numerator//x.denominator)
def upper(x):return F(ceil(x*2**90),2**90)
def validate_weight():
    # x^2=1-1/sqrt(2), compare by squaring positive rationals.
    x=binary('0.5411961001461969844')
    for sign in [-1,1]:
        y=x/(1+F(sign,2**53))
        assert 0<y<1 and sign*(2*(1-y*y)**2-1)>0
def enclose_raw(r):
    h,A,L,B,n,f,p=map(int,[r[k] for k in ('rows','A','burn','block','oddstates','fan','partners')])
    assert 1<=h<=16 and A==8*(h+1) and L==h+2 and B==22*(h+1)
    assert 1<=n<2_000_000 and 0<=f<h+3 and 0<p<2000
    m=(6*A+4*(L+B)+10)*h*(6+f)+p+(n+63)//64+L+B+160
    eps=F(m,2**51)
    assert 0<eps<F(1,10**8)
    rho=binary(r['rho'])*(1+eps)
    sigma=binary(r['sigma'])*(1+eps)
    assert 0<=rho<F(1,10**20) and 0<sigma<F(1,10**20)
    center=tuple(binary(r[t]) for t in ('sum','m2','m4'))
    radius=[]
    for s,v in enumerate(center):
        assert v>0
        q=sigma*(1+F(B,L))**(2*s)
        assert 0<q<F(1,10**13)
        radius.append(v*upper((1+eps)/((1-rho)**2*(1-q))-1))
    return center,tuple(radius)
def normalize(a,d,h):
    assert all(x>y>=0 for x,y in zip(a,d))
    for j in range(3):
        if j==0:yield (a[0]-d[0],a[0]+d[0])
        else:
            scale=(3*h*h)**j
            yield ((a[j]-d[j])/((a[0]+d[0])*scale),(a[j]+d[j])/((a[0]-d[0])*scale))
def bounds(rows):
    validate_weight()
    D=[UNIT];P=[UNIT];E=[ZERO];G=[ZERO];R=[ZERO];Z=[UNIT]
    for h,r in enumerate(rows,1):
        assert h==int(r['rows'])
        a,e=enclose_raw(r)
        E.append(e);Z.append(a)
        # D=1/Z, P=|D|. Majorize the full inverse difference by
        # P (EP) + P (EP)^2 + ... using only nonnegative series.
        D.append(neg(conv(Z,D,h,1)))
        P.append(absolute(D[h]))
        G.append(conv(E,P,h,1))
        R.append(add(conv(G,P,h,1),conv(G,R,h,1)))
        vals=list(normalize(a,e,h))+list(normalize(neg(D[h]),R[h],h))
        yield h,vals
def show(t,up):
    n=10**13
    k=ceil(n*t) if up else int(n*t)
    assert t>0
    return f'{k//n}.{k%n:013d}'
def main():
    if not __debug__:raise RuntimeError('run without optimization')
    path=Path(sys.argv[1] if len(sys.argv)>1 else 'results/strip_raw.csv')
    with open(path) as stream:rows=list(csv.DictReader(stream))
    w=csv.writer(sys.stdout,lineterminator='\n')
    w.writerow(['rows']+[k+suffix for k in NAMES for suffix in ['_lo','_hi']])
    mx=0
    for h,lst in bounds(rows):
        mx=max(mx,max(float(v/u-1) for u,v in lst))
        w.writerow([h]+[show(t,flag) for a in lst for flag,t in enumerate(a)])
    print('before decimal display, maximum relative interval width',mx,file=sys.stderr)
if __name__=='__main__':main()
