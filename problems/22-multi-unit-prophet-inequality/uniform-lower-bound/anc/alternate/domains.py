"""Independently build rational parameter boxes for the curvature calculation."""
from math import isqrt,exp,log,log1p,lgamma
from fractions import Fraction as F
from pathlib import Path
import sys
if not __debug__:raise SystemExit('assertions required')

H=1<<48
T=1<<30
S=1<<46
def floor(x):return x.numerator//x.denominator
def roof(x):return -floor(-x)
def root(n,d,above=False):
    return F(isqrt(n*(1<<128)//d)+int(above),1<<64)

def polynomial(k,d,e):
    v=820 if k==1 else 85 if k==2 else 0
    return (15250+11750*e-1500*e*e-10000*d*e-10300*d*d-v)/100000

def cap(l,k,m):
    n=k+m
    c=root(l*m,l+m)*polynomial(l,root(l,m*(l+m),True),root(m,l*(l+m)))
    required=c/(m*(1-c/k))
    # A numerical estimate, followed by the full integer binomial sum.
    x,y=k/n,1
    coef=[lgamma(n+1)-lgamma(j+1)-lgamma(n+1-j) for j in range(k)]
    for _ in range(38):
        p=(x+y)/2
        z,r=log(p),log1p(-p)
        tail=sum(exp(v+j*z+(n-j)*r) for j,v in enumerate(coef))
        if tail<float(required):y=p
        else:x=p
    v=int(y*T)+2
    assert k*T<=n*v and 0<v<T
    a=(T-v)**n
    total=a
    for j in range(1,k):
        a,rem=divmod(a*(n-j+1)*v,j*(T-v))
        assert not rem
        total+=a
    assert total*required.denominator<=T**n*required.numerator
    return F(v,T)

def main(source):
    for j,line in enumerate(source.read_text().splitlines(),1):
        flag,*data=line.split()
        l,u,a,b=map(int,data[:4])
        if flag=='S':
            assert 1<=l<=u<=720 and a in (3001,6001) and b==0
            k=l
            h,r=root(1,u),root(a+l,a*l,True)
            d,D=F(0),root(u,a*(u+a),True)
            e=root(a,u*(u+a))
            p,q=F(0),cap(l,u,a)
            c=polynomial(k,D,e)
            mul=(1-e*c)*F(u+a,a)
            step=F(1,a)
        else:
            assert flag=='D'
            assert 24<=l<=90 and (l<u<=90 or (l==90 and not u))
            assert 0<=a<b<=1000
            h,r=F(1,u) if u else F(0),F(1,l)
            p,q=F(a,1000),F(1)
            d,D=p*h,min(F(b,1000*l),root(b,3001000,True))
            k=min(4096,floor(max(l*l,3001*p)/(1-p)))
            step=min(F(1,3001),F(b,1000*l*l))
            c=polynomial(k,D,(1-F(b,1000))*h)
            mul=F(1)
        print(j,flag,*data,k,floor(h*H),roof(r*H),floor(p*H),roof(q*H),
              floor(d*H),roof(D*H),roof(step*T),floor(c*S),roof(mul*H))

if __name__=='__main__':main(Path(sys.argv[1]))
