"""Exact scalar test for the quartic-symmetry theorem. Python 3.9+."""
from fractions import Fraction as Q
from math import comb, factorial

def require(x):
    if not x:
        raise ArithmeticError("unproved sign")

def add(*args):
    out = [Q(0)] * max(map(len,args))
    for p in args:
        for i,v in enumerate(p):
            out[i] += v
    return out

def scale(c,p):
    return [c*x for x in p]

def mul(p,q):
    out = [Q(0)]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q):
            out[i+j] += a*b
    return out

def lin(c,k):
    return [comb(k,i)*c**i for i in range(k+1)]

def positive(p,lo,hi,depth=0):
    """Strict positivity from the coefficients in z of
    (1+z)^n p((lo+hi*z)/(1+z)), z >= 0. Include the endpoint at infinity."""
    n=len(p)-1
    b=[Q(0)]*(n+1)
    for i,a in enumerate(p):
        for j in range(i+1):
            s=a*comb(i,j)*lo**(i-j)*hi**j
            for k in range(n-i+1):
                b[j+k]+=s*comb(n-i,k)
    if min(b)>0:
        return 1
    require(depth<16)
    mid=(lo+hi)/2
    return positive(p,lo,mid,depth+1)+positive(p,mid,hi,depth+1)

# t=exp(y/4), F=ay+bt+ct^6-h. The term U adds r*(t^4-1).
a,b,c,h=[Q(n,1000000) for n in (321862,1790394,65826,1805493)]
r=Q(24,25)
u=Q(4,5)/(r*r+Q(2,5))
H=Q(2625,10000)
H0=H-Q(1,1000000)
D={0:a,1:b/4,6:3*c/2}
U=[-r-h,b,0,0,r,0,c]
W=[sum(v*w/(2+Q(i+j,2)) for i,v in D.items() for j,w in D.items() if i+j==k)
   for k in range(13)]
# For t>=4 the unlogged part U(t)>0 and u*U(t)^2 > t^8+W(t).
P=add(scale(u,mul(U,U)),scale(-1,W),[0]*8+[-1])
right=positive(P[::-1],Q(0),Q(1,4))
require(sum(v*Q(4)**i for i,v in enumerate(U))>0)
# For t<=1/64, y<=-16. Bound Psi by -9/10 -2y -u(a*y-2.70)^2.
t=Q(1,64)
require(sum(v*t**i for i,v in enumerate(U))<-Q(27,10))
require(sum(v*t**i for i,v in enumerate(W))+t**8<Q(1,10))
require(2*u*a*(16*a+Q(27,10))>2)
require(-Q(9,10)+32-u*(16*a+Q(27,10))**2<H)
# t = 2^k (1+x)/(1-x), 0<=x<=1/3. y=8*(k atanh(1/3)+atanh(x)).
N=15
L=[Q(1,i) if i%2 else Q(0) for i in range(2*N)]
L3=sum(v*Q(1,3)**i for i,v in enumerate(L))
err=8*7*Q(1,3)**(2*N+1)/((2*N+1)*(1-Q(1,9)))
bound=20*a+sum(abs(v)*Q(4)**i for i,v in enumerate(U))
require(err<1 and H0+err*(2+2*u*a*bound)<H)
counts=[]
for k in range(-6,2):
    def clear(p,n):
        return add(*(scale(v*Q(2)**(k*i),mul(lin(1,i),lin(-1,n-i)))
                     for i,v in enumerate(p)))
    Y=scale(8,add([k*L3],L))
    UY=add(clear(U,6),scale(a,mul(Y,lin(-1,6))))
    p=add(mul(add([1+H0],scale(2,Y)),lin(-1,12)),
          scale(u,mul(UY,UY)),scale(-1,clear(W,12)),
          scale(-1,clear([0]*8+[1],12)))
    counts.append(positive(p,Q(0),Q(1,3)))
# Positive slack in the Gaussian entropy comparison. pi>3.1415926.
alpha=Q(117,1000)
A=u*r*r/(1-u)
require(2*u*r*r/(2-u)==Q(4,5))
p=(1-(A-Q(4,5))*alpha)/(1+Q(2,15)*alpha)
require(p>0)
slack=Q(1,5000)
require(Q(31415926,10**7)*p*sum((1-H-slack)**j/factorial(j) for j in range(13))>6)
# Uniform targets, negative v.  Use c0 to subtract the known trace.
c0=Q(467,1000)
K=Q(221,1000)
require(c0*c0<K)
# s=((1-t)/(1+t))^2. Bound (log(s)/(s-1)-c0)^2/(1+2/s).
x=add(mul([1,1],[1,0,-Q(2,3)]),[-c0,c0])
poly=add(scale(K,add(lin(-1,2),scale(2,lin(1,2)))),scale(-1,mul(x,x)))
pieces=positive(poly,Q(-1),Q(1))
# If alpha>=.117, log sigma >= log(1+alpha/3)/2 and -mean log J <.1693
require(Q(3765,20000)-Q(1,2)*(alpha/3-(alpha/3)**2/2)<Q(1693,10000))
for n in range(6,11):
    upper=Q(n,8)*sum(Q((-1)**i,1)/(Q(n+2,2)+i)**2 for i in range(101))
    v=4*n*upper*((1-c0)**2+(n-1)*K)
    from math import isqrt
    root=Q(isqrt((v*10**16).numerator//(v*10**16).denominator)+1,10**8)
    require(root**2>v)
    z=Q(1693,10000)+Q(1,n)+Q(1,3*n*n)+(n*c0-1)/(n+2)+root
    require(z<3)
    ub=sum(z**j/factorial(j) for j in range(19))+Q(6,5)*z**19/factorial(19)
    value=Q(3,2*(n+2))*(1-1/ub)**2
    print("negative end",n,"upper millionths",int(value*10**6)+1)
    require(value<alpha)
# Uniform positive branch, using the tighter radial bound for dimensions 6 and 7.
for n in [6,7]:
    eta=Q((n+3)*(n+4),(n+1)*(n+2))
    require(Q(16,15)**2*((n+8)/eta-n)/2<Q(13,10)**2)
for w,b0 in [(Q(282,100),Q(3,10)),(Q(316,100),Q(51,100))]:
    k=Q(279,1000)
    require(3*k*k<2*alpha and k*w>b0)
    require(15*(k*w-b0)**2>Q(1,5)+(1-2*k)*w)
    require(30*k*(k*w-b0)>(1-2*k))
print("verified both tails and compact pieces",counts,"right pieces",right)
print("verified angular weight with",pieces,"pieces")
print("H =",H,"p =",p,"strict doubled slack >",slack)
