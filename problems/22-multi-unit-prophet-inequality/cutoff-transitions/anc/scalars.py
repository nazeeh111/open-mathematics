"""Exact scalar checks, including the infinite tail and asymptotic constants."""
from fractions import Fraction as F
from math import comb, factorial, isqrt


def require(t,msg):
    if not t:
        raise ArithmeticError(msg)


def sqrt_interval(x):
    z = 10**18
    a = isqrt(int(x*z*z))
    return F(a,z),F(a+1,z)


def exp_interval(x):
    require(0<=x<=15,"exponent")
    s=t=F(1)
    n=80
    for i in range(1,n+1):
        t=t*x/i
        s+=t
    return s,s+t*x/(n+1-x)


def log_interval(x):
    require(1<=x<=2,"log")
    t=(x-1)/(x+1)
    n=24
    a=sum(2*t**(2*i+1)/(2*i+1) for i in range(n))
    return a,a+2*t**(2*n+1)/((2*n+1)*(1-t*t))


def atan_interval(t):
    a=sum((-1)**i*t**(2*i+1)/(2*i+1) for i in range(20))
    return a,a+t**41/41


def tail(k,theta,c,r,h,z,log_bound,floor,avg):
    N=512
    L=-(-N*theta//1)
    j=k-1
    lam=c/theta
    # The cutoff lower bound is valid from this point onwards.
    test=N*r*lam**j/factorial(j)
    require(test>h*exp_interval(lam*(N+1)/(N-lam))[1],"binomial")
    a=F(k*(k-1),2)
    b=c*c/2
    # (1+a/x)(1-b/(x-c)) > .99, after clearing x(x-c).
    def poly(x):
        return (x+a)*(x-c-b)-F(99,100)*x*(x-c)
    require(poly(L)>0 and poly(L+1)>poly(L),"quadratic")
    base=c**k/factorial(j)/exp_interval(c)[1]
    require(base>floor,"Poisson")
    u=theta+F(1,N)
    require(u*exp_interval(log_bound)[0]>1,"log bound")
    A=1-F(3,4)*u-u*log_bound/2
    require(A-(1-A)*c/(L-c)-F(1,L)>avg,"mean profile")
    require(F(99,100)*floor*avg>z,"comparison")
    print("infinite tail",k,"starts at",L,"active rejections",
          "payoff exceeds",F(99,100)*floor*avg)


def tails():
    target=F("0.15265")
    for k,h,H in ((4,F(".416"),F(".411")),(5,F(".453"),F(".447"))):
        upper=sqrt_interval(F(k))[1]
        require(1-h/k>F(".89"),"rate")
        for a,v in ((target,h),(target-F(1,400),H)):
            require(a*upper+F(".1175")-F(".015")/upper<v,"stopped loss")
    tail(2,F(".2"),F("1.68"),F(".827"),F(".346"),F(".346"),
         F("1.61"),F(".526"),F(".669"))
    tail(4,F(".3"),F("3.6"),F(".89"),F(".416"),F(".411"),
         F("1.21"),F(".764"),F(".572"))
    tail(5,F(".3"),F("4.08"),F(".89"),F(".453"),F(".447"),
         F("1.21"),F(".796"),F(".572"))


def moment(n):
    return sum(F(comb(n,j)*(-1)**j)*
               sum(F(comb(j,i)*factorial(i),(1+j)**(i+1)) for i in range(j+1))
               for j in range(n+1))


def constants():
    # Machin's formula.
    f,g=atan_interval(F(1,5)),atan_interval(F(1,239))
    p0,p1=F("3.141592653589793238"),F("3.141592653589793239")
    require(p0<16*f[0]-4*g[1] and 16*f[1]-4*g[0]<p1,"pi")
    m,u,v=map(moment,(2,3,4))
    require(m==F(7,54) and u*u<m*v,"moments")
    d=(u*u-m*v)/(24*m**3)
    print("moments",m,u,v,"correction",d)
    a,b,e=F(".15015"),F(".1175"),-F(".015")
    c2=m/(2*p0)
    cmax=sqrt_interval(c2)[1]
    for M in range(4,16):
        t=F(".69")-F(".073")*sqrt_interval(F(M))[1]
        require(a-F(".103")/M>cmax*(1-t/M),"bounded M")
    require(a-F(".103")/16>cmax,"remaining budgets")
    # Enclose in units of 10^(-15), then use monotonicity.
    X=lambda p: 2*p*a*a/m
    Y=lambda p: 4*p*a*b/m
    Z=lambda p: 2*p*(b*b+2*a*e)/m-2*d
    def small(x):
        return F(x*10**15//1,10**15)
    x,y,z=[(small(f(p0)),small(f(p1))+F(1,10**15)) for f in (X,Y,Z)]
    gamma=[x[0]-1-log_interval(x[0])[1],x[1]-1-log_interval(x[1])[0]]
    beta=[(1-1/t)*v for t,v in zip(x,y)]
    kappa=[]
    for i,p in enumerate((p0,p1)):
        t=(1-1/x[i])*z[i]+y[i]**2/(2*x[1-i]**2)
        kappa.append(F(".15265")*(x[i]-1)*sqrt_interval(2*p)[i]*exp_interval(t)[i])
    for label,interval,floor in (("x",x,10927637),("y",y,17102861),("z",z,4826689),
                                 ("gamma",gamma,40537),("beta",beta,1451846),
                                 ("prefactor",kappa,1258550)):
        lo,hi=interval
        require(floor<lo*10**7<=hi*10**7<floor+1,label)
        print(label,"in units of 1e-7 between",floor,"and",floor+1)


def geometry():
    # Moments from the geometric continuation A = 0 or 1 + A'.
    ma=[F(1)]
    for j in range(1,5):
        ma.append(sum(comb(j,i)*ma[i] for i in range(j)))
    def jump(j):
        return sum(comb(j,i)*ma[i]*(-1)**i for i in range(j+1))/2**j
    require((jump(1),jump(2),jump(4))==(0,F(1,2),F(19,8)),"geometric moments")
    M=1000
    q=F(1,2)
    v=(M*moment(2)-1)/2
    require(v>64 and 64**2>16*(3*64+F(13,4)),"absolute moment")
    require(q*(1+M*q)*(5*M-3)<2*M*(M+1),"radius")
    print("Removing the exhaustion correction fails at M=1000, q=1/2, j=1")


def fourier():
    # Machin's formula is checked in constants().
    pi,e=F("3.14"),F("2.71")
    require(exp_interval(F(1))[0]>e,"e")
    m,u,v=map(moment,(2,3,4))
    def A(s):
        return m*s*s/2-v*s**4/24
    B=lambda q: 1+4*q+q*q
    L=lambda q: u*(7-3*q+q*q)/6
    z=F(3,10)
    # q >= z. Both L(q) and sqrt(B(q))/q decrease.
    d=F(7,2)
    a=F(".0336")
    require(m/2-v*d*d/24>a,"low frequencies above split")
    require(L(z)/(2*pi*a)+2*sqrt_interval(B(z))[1]/(pi*d*z)<F("1.34"),"large q")
    # q <= z. Concavity gives the two intermediate bounds by endpoints.
    d=F(5,2)
    a=F(".0283")
    require(m/2-v*B(z)*d*d/24>a,"low frequencies below split")
    require(1-F(7,2)/exp_interval(d)[0]>F(".7"),"density")
    long=F(".19")
    require(F(".28")-F(".4")/F("4.5")>long,"cosine integral")
    require(min(A(F(15,8)),A(F("4.5")))>long,"first range")
    require(A(F(7,4))>F(".174") and F(9,8)*F(".174")>long,"second range")
    require(2*(F(1,2)+z/(3*(1-z)))<=F(9,7),"sum")
    r=F("1.38")
    require(L(0)/(2*pi*a)+F(23,7)/(pi*d*e*long)<r,"small q")
    require((3-r)**2>F(5,2),"total")
    print("Pooled Poisson comparison at most 1.38 q. Uniform coefficient 3.")


if __name__=="__main__":
    tails()
    constants()
    geometry()
    fourier()
