"""Alternative fully rational inequalities for the large k branch."""
from fractions import Fraction as F
from math import factorial
a,b,R=F(249,500),F(27,10),F(4)
def exp_minus(x, N=104):
    assert 0<=x<N+2
    lo=sum(x**i/factorial(i) for i in range(N+1))
    hi=lo+x**(N+1)/factorial(N+1)/(1-x/(N+2))
    return 1/hi,1/lo
def atan_lower(x):
    return sum((-1)**j*x**(2*j+1)/(2*j+1) for j in range(10))
pi_lower=4*(atan_lower(F(1,2))+atan_lower(F(1,3)))
assert pi_lower>F(314,100)
assert F(7982,10000)**2*pi_lower>2
def integral_bounds(degree):
    assert degree%2==0
    L,H=exp_minus(R*b)
    il,ih=(1-H)/b,(1-L)/b
    total=ih
    # I_n = integral of x^n exp(-b*x) from 0 to 4
    for n in range(1,2*degree+1):
        il,ih=(n*il-R**n*H)/b,(n*ih-R**n*L)/b
        if n%2==0:
            j=n//2
            coeff=(-a)**j/factorial(j)
            total+=coeff*(il if coeff<0 else ih)
    return total+H/b
def show(title,z):
    v=-(-(z*10**12).numerator//(z*10**12).denominator)
    print(title,"less than or equal to",v,"/ 10^12")
k=576
assert b*b>2*a
assert F(1,4*k)+(6+F(1,2*k))**2/(72*k)<F(1,2)-a
integ=integral_bounds(36)
show("integral",integ)
assert integ<F(333,1000)
edge=exp_minus(3*b)[1]
show("tail",edge)
assert edge<F(304,10**6)
tilt=F(7982,10000)*(integ+b/(8*k))+edge
show("moment",tilt)
c,h=F(1518,10**4),F(15165,10**5)
assert tilt<F(267,1000)<exp_minus(F(1,2)+2*b*c)[0]
assert 4*h*h>F(1,12) and (4*h*h-F(1,12))**2>F(31,720*k)
assert c-h>F(1,10**4)
print("certified excess coefficient greater than",c-h)
