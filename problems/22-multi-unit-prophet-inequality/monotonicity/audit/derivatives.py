"""Check the harmonic and Stirling inequalities after clearing the positive denominators."""
from math import comb
from fractions import Fraction as F
if not __debug__:raise SystemExit("enable assertions")

def product(x,y):
    out=[F(0)]*(len(x)+len(y)-1)
    for i,a in enumerate(x):
        for j,b in enumerate(y):
            out[i+j]+=a*b
    return out

def add(x,y,s=1):
    out=[F(0)]*max(len(x),len(y))
    for i,c in enumerate(x):out[i]=c
    for i,c in enumerate(y):out[i]+=s*c
    return out

def xp(n):return [F(0)]*n+[F(1)]
def lp(n):return [F(comb(n,j)) for j in range(n+1)]
def diff(p):return [j*c for j,c in enumerate(p) if j]

def calculation(harmonic,g):
    n=max(g)
    # R(t)-R(t/(1+t)), with common denominator (1+t)^n
    f=[]
    for j,a in g.items():
        f=add(f,product(xp(j),add(lp(n),lp(n-j),-1)),a)
    if harmonic:
        base=add(f,product(xp(1),lp(n-1)))
        den=lp(n)
        q=lp(n-1)
    else:
        base=product([0,2],add(f,lp(n)))
        den=product(lp(n),[2,1])
        q=product(lp(n-1),[2,1])
    # derivative of log(1+t)-base/den
    poly=add(product(den,q),add(product(diff(base),den),product(base,diff(den)),-1),-1)
    r=[F(0)]*len(poly)
    for i in range(len(poly)):
        r[i]=poly[i]-sum(r[i-j]*comb(n-1,j) for j in range(1,min(i,n-1)+1))
    assert not any(product(r,lp(n-1))[len(poly):])
    assert all(a>=0 for a in r) or all(a<=0 for a in r)
    print("H" if harmonic else "S",n,[(j,str(a)) for j,a in enumerate(r) if a])

h={1:F(1,2),2:-F(1,12)}
s={1:F(1,12)}
calculation(True,h)
calculation(True,{**h,4:F(1,120)})
calculation(False,s)
calculation(False,{**s,3:-F(1,360)})

# Constant comparisons in the remainders and the integral tail.
from math import factorial
atan=lambda x:sum((-1)**j*x**(2*j+1)/(2*j+1) for j in range(10))
pi0=4*(atan(F(1,2))+atan(F(1,3)))
assert 2*pi0*F(398943,10**6)**2>1
assert sum(F(137,10)**j/factorial(j) for j in range(26))>500000
term=lambda i:F(10**i,factorial(i))
exp10=sum(term(i) for i in range(46))+2*term(46)
assert sum(term(i) for i in range(41))+term(40)+84*exp10/2**46<22027
print('Verified the normalizing constant, quadrature tail and small-quota accumulator bound')
