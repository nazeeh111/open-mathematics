from fractions import Fraction as F
from math import factorial
from pathlib import Path
h=F(1,1800)
N=1800
m=N-4
c=F(m,m-1)
r=F('0.89454')
# Coefficient identities via interpolation at six points. After clearing
# denominators both differences have degree at most five.
for n in range(11,17):
    cc=F(n,n-1)
    scale=(n-1)**2*(n-2)*(n+4)**2
    assert (cc-3*cc**2/(n-2)-1+F(2,n+4)+F(20,(n+4)**2))*scale==n**2*(n-156)+104*n-24
    assert ((n+4)*cc**2/(2*n)-F(1,2)-F(3,n+4))*(2*(n-1)**2*(n+4))==35*n-10
# Monotone upper bounds for 0<h<=1/1800.
assert c*(1+c*F(N,m)/2)<=2
assert c*F(6,m-2)<2
assert (10+60*h)/(1+h)<F('10.1')
R=F(N,m-1)
assert R*(5+4*h)<6
assert -1+27+4*R<31 and -27+3*R<0
assert max(31*h,h*(F('13.5')+23*h*31)/(1-23*h))<F(1,40)
assert max(1+c*7/m,4*h+c*(1+F(7,m)))<F('1.02')
assert F(124,23)+F('4.54')<12
assert 4*h<F(1,40)
def U(x): return 4+3*x+x*x+F(x**3,6)
assert sum(F(1,factorial(t)) for t in range(7))>F("2.718")
tail=276*U(22)/F('2.718')**22+U(23)/F('2.718')**23
assert tail<F('0.0002')
mg=60*r*F("1.117875")-F('59.984012')-F('11.32')*h-F('0.0002')
assert mg>F("0.008")
print("tail upper",float(tail),"mg lower",float(mg),mg)
# Use direct linear interpolant (lies below concave envelope). Alternate
# degree 13/12 Taylor bounds on exp(-1/90), then recur outward at 50 places.
Z=10**50
def exp_one_step(d):
    return sum(F((-1)**i,90**i*factorial(i)) for i in range(d+1))
a,b=exp_one_step(13),exp_one_step(12)
A=a.numerator*Z//a.denominator
B=-((-b.numerator*Z)//b.denominator)
p=q=Z
weights=[int(x) for x in Path('../h.txt').read_text().split()]
assert len(weights)==2071 and 0<=weights[0] and weights[-1]<2*10**9
lower=upper=F(weights[0],10**9)
for l in range(1,2071):
    x,y=F(l-1,90), F(l,90)
    pp=p*A//Z
    qq=-((-q*B)//Z)
    w=F(90*(weights[l]-weights[l-1]),10**9)
    assert w>=0 and pp<=qq
    lower+=w*(p*U(x)-qq*U(y))/Z
    upper+=w*(q*U(x)-pp*U(y))/Z
    p,q=pp,qq
assert lower>=F('1.117875')
print('direct reward interval scaled by 10^20', (lower*10**20)//1, -((-upper*10**20)//1))
print('number of weights',len(weights),'height min/max',weights[0],weights[-1])
