"""A rational certificate for the optimized exponential base in elliptic.tex.

No external libraries. Operations round out to a mesh of 10^-55. The radius
and Taylor remainder bounds are proved in the manuscript. Numbers are printed
from integers, with no conversion to binary floating point.
"""
from fractions import Fraction as F

D=10**55
ORDER=34


def require(q,reason):
    if not q:
        raise ArithmeticError(reason)


class I:
    __slots__=('a','b')

    def __init__(self,a,b):
        require(type(a) is int and type(b) is int and a<=b,'bounds')
        self.a,self.b=a,b

    def __neg__(self):
        return I(-self.b,-self.a)

    def __add__(self,v):
        v=q(v)
        return I(self.a+v.a,self.b+v.b)

    __radd__=__add__

    def __sub__(self,v):
        return self+-v

    def __rsub__(self,v):
        return -self+v

    def __mul__(self,v):
        v=q(v)
        a=(self.a*v.a,self.a*v.b,self.b*v.a,self.b*v.b)
        return I(min(a)//D,-((-max(a))//D))

    __rmul__=__mul__

    def __truediv__(self,v):
        v=q(v)
        require(v.a>0,'nonpositive divisor')
        return self*I(D**2//v.b,-((-D**2)//v.a))

    def __repr__(self):
        def part(z):
            return ('-' if z<0 else '')+str(abs(z)//D)+'.'+str(abs(z)%D).zfill(55)
        return '['+part(self.a)+', '+part(self.b)+']'


def q(z):
    if isinstance(z,I):
        return z
    require(type(z) is int or type(z) is F,'rational required')
    z=F(z)*D
    return I(z//1,-((-z)//1))


def error(v):
    z=q(v)
    require(z.a>=0,'negative error')
    return I(-z.b,z.b)


def arctan_inverse(n):
    return q(sum(F((-1)**j,(2*j+1)*n**(2*j+1)) for j in range(45)))+error(F(1,n**91))


PI=16*arctan_inverse(5)-4*arctan_inverse(239)
LN2=q(sum(F(2,(2*j+1)*3**(2*j+1)) for j in range(65)))+error(F(3,3**131))


def exp(x):
    if x.a!=x.b:
        return I(exp(I(x.a,x.a)).a,exp(I(x.b,x.b)).b)
    if -8*D<=x.a<-4*D:
        y=exp(x/2)
        return y*y
    require(-4*D<=x.a<=x.b<=4*D,'exponential range')
    r=w=q(1)
    for j in range(1,101):
        w=w*x/j
        r+=w
    # e^4 < 81. All derivatives have the same bound.
    from math import factorial
    return r+error(F(81*4**101,factorial(101)))


def tangent():
    # tan(x)=sum_{j>=1} a[j] x^(2j-1)
    a=[F(0),F(1)]
    for j in range(2,146):
        a.append(sum(a[k]*a[j-k] for k in range(1,j))/(2*j-1))
    return list(map(q,a))


TAN=tangent()


def sinecos(x):
    require(0<=x.a<=x.b<=2*D,'trigonometric range')
    u=q(1)
    a=q(0)
    b=q(1)
    for k in range(1,79):
        u=u*x/k
        if k%2:
            a+=u*(-1)**(k//2)
        else:
            b+=u*(-1)**(k//2)
    from math import factorial
    e=error(F(2**79,factorial(79)))
    return a+e,b+e


def evaluate(t,a):
    """Return G(t,a), H(t,a), H_t(t,a), with H_a=4G."""
    t=q(t)
    a=q(a)
    r=exp(-PI*t)
    require(0<r.a<=r.b<=D//10,'nome range')
    x=PI*a
    require(0<=x.a<=x.b<=4*D//5,'log cosine range')
    # Omitted powers of x begin at x^292 and the coefficients are <=1.
    z=x*x
    v=q(1)
    g=LN2
    w=LN2*a
    for j,b in enumerate(TAN[1:],1):
        v*=z
        g-=b*v/(2*j)
        w-=b*v*a/(2*j*(2*j+1))
    tail=error(F(4,5)**292/(1-F(4,5)**2))
    g+=tail-PI*t/4
    w+=tail
    h=PI*t*(q(F(1,4))-a)+4*w
    derivative=PI*(q(F(1,4))-a)
    s,c=sinecos(2*x)
    sn,cs=q(0),q(1)
    powers=[q(1)]
    for _ in range(ORDER):
        powers.append(powers[-1]*r)
    for l in range(1,ORDER+1):
        sn,cs=sn*c+cs*s,cs*c-sn*s
        for k in range(1,ORDER//l+1):
            u=powers[k*l]*(1 if k%2 else (-1)**(l+1))
            g+=2*u*cs/l
            h+=4*u*sn/(PI*l*l)
            derivative-=4*k*u*sn/l
    tail=error(F(8*(ORDER+1)**2,10**(ORDER+1)))
    return g+tail,h+tail,derivative+tail


def max_location(t):
    a,b=0,D//4
    require(evaluate(t,I(a,a))[0].a>0 and evaluate(t,I(b,b))[0].b<0,'no interior maximum')
    for _ in range(76):
        m=(a+b)//2
        g=evaluate(t,I(m,m))[0]
        if g.a>0:
            a=m
        elif g.b<0:
            b=m
        else:
            break
    return I(a,b)


def check():
    t0=q(F('0.8314147636073805'))
    t1=q(F('0.8314147636073806'))
    def enclose(t,decimal):
        a=q(F(decimal))+error(F(1,10**21))
        require(evaluate(t,I(a.a,a.a))[0].a>0 and evaluate(t,I(a.b,a.b))[0].b<0,
                'endpoint maximizer location')
        return a
    a0=enclose(t0,'0.1563238196854573578523')
    a1=enclose(t1,'0.1563238196854573163028')
    d0=evaluate(t0,a0)[2]
    d1=evaluate(t1,a1)[2]
    require(-91*D<d0.a*10**18<=d0.b*10**18<-90*D and
            196*D<d1.a*10**18<=d1.b*10**18<197*D,'derivative bracket')
    ts=I(t0.a,t1.b)
    # G is strictly decreasing in a. Test the two sides for all t in ts.
    a=I(a1.a-D//10**16,a0.b+D//10**16)
    require(evaluate(ts,I(a.a,a.a))[0].a>0 and evaluate(ts,I(a.b,a.b))[0].b<0,
            'maximizer location')
    rate=evaluate(ts,a)[1]
    base=exp(-rate)
    require(q(F('0.73778837825963')).a<rate.a<=rate.b<q(F('0.73778837825964')).b,
            'exponent')
    require(q(F('0.47817027873657')).a<base.a<=base.b<q(F('0.47817027873659')).b,
            'base')
    for name,value in [('aspect ratio',ts),('cutoff',a),('exponent',rate),('base',base)]:
        print(name,value)
    return ts,a,rate,base


if __name__=='__main__':
    check()
