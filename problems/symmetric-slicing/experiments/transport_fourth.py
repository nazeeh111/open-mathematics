"""Exact scalar and quadratic certificates for the fourth-degree estimate.

The directional reduction and knot grid follow sec. 6 of T. Laarhoven,
https://hexagonmath.org/pdf/2612.01886v3#page=17. The derivative values
and the supporting parameters below were refitted for the fourth-degree
correction. No floating-point calculations or third-party packages.
"""
from fractions import Fraction as Q
from math import comb, factorial, lcm
from functools import lru_cache

H, t, R = Q(".3765"), Q(".0011"), Q("2.2")
alpha, eta, beta, rho = map(Q, (".000026", ".000022", ".055", ".24"))
lo, hi = Q("4.4"), Q("1.6")
D = lo + hi
eps, pm, M = Q(".3"), Q(".57"), Q("1.6")
r, F0, *B = [Q(a, 10**8) for a in (
    22854521, 13865379, 26248140, 28564629, 30230491, 32670570, 35661812,
    39763483, 42269633, 45199540, 48726259, 52917749, 58250466, 61358366,
    64839061, 68797901, 73270467, 78499682, 81392430, 84486001, 87829698,
    91443401, 95348920, 99592482, 104178739, 109175439, 114595112,
    120509078, 126369720, 132717930, 139648950, 147139390, 155308350)]
WIDTH = [Q(4,5)]*5+[Q(2,5)]*5+[Q(1,5)]*5+[Q(1,10)]*10+[Q(9,100)]*5
# Rows are m,p,a,b in units of 10^(-10).
TABLE = [
    (9000000000, 12297528795, 0, 8001276078),
    (9150000000, 11641969203, 9156882929, 2112851307),
    (9300000000, 10939053804, 11201359604, 1029093665),
    (9400000000, 10552794499, 12197413594, 526856501),
    (9450000000, 10382132672, 12596424911, 334561947),
    (9475000000, 10306223116, 12750822259, 265407053),
    (9500000000, 10237872507, 12888631585, 203814759),
    (9550000000, 10208937297, 12944245149, 179481115),
    (9600000000, 10180317156, 12991547394, 160587274),
    (9650000000, 10158294978, 13026067981, 147405699),
    (9700000000, 10133763297, 13061248168, 134954903),
    (9750000000, 10105801676, 13098951507, 122350669),
    (9800000000, 10079697915, 13131478515, 112621122),
    (9850000000, 10038765760, 13173897947, 102283040),
    (9900000000, 10010741564, 13200353847, 97212017),
    (9925000000, 9986659192, 13221398434, 94007586),
    (9950000000, 9933950612, 13267052377, 87191460),
    (10000000000, 9826158948, 13364346040, 72282226),
    (10100000000, 9614886288, 13561642761, 41413119),
    (10200000000, 9410125896, 13761061208, 9420599),
    (10500000000, 8831556854, 14349626941, -87535850),
    (10800000000, 8302377888, 14952554706, -193406248),
    (12000000000, 6581380563, 17426000983, -685377441),
    (14000000000, 5700000000, 20849991935, -1641345111),
    (16000000000, 5700000000, 26172999438, -3569319286),
]
ROWS = [tuple(Q(a,10**10) for a in row) for row in TABLE]


def check(flag, label):
    if not flag:
        raise ArithmeticError(label)


def quadratic():
    """Positive definiteness in j,d,v,z,w,x by rational Schur complements."""
    check(Q("4.61")**2 > Q(85,4) and (Q("3.83")-1)**2 > 8, "rounding")
    P = [[Q(0)]*6 for _ in range(6)]
    for i, k in enumerate([2*pm/15,beta,1,rho,eta,alpha]):
        P[i][i] = k

    def subtract(i,j,k):
        P[i][j] -= t*k/2
        P[j][i] -= t*k/2

    for i in [0,1]:
        subtract(i,0,5)
        subtract(i,2,2*lo+Q("4.61")*D+4)
        subtract(i,3,2*lo+3*Q("4.61")*D+4)
        subtract(i,4,1)
    subtract(2,5,Q("3.83")*R)
    subtract(2,2,2*R)
    subtract(3,3,(3+1/eps)*R)
    for i in range(6):
        check(P[i][i] > 0, ("pivot", i))
        for j in range(i+1,6):
            for k in range(i+1,6):
                P[j][k] -= P[i][k]*P[j][i]/P[i][i]


def interpolate():
    """Row allowances for a lower bound on the second derivative."""
    check(ROWS[0][0] == Q(".9") and ROWS[-1][0] == M and M < R,"range")
    check(all(p >= pm for m,p,a,b in ROWS),"p bound")
    allowances = [Q(0)]*len(ROWS)
    for i, (row,next_row) in enumerate(zip(ROWS,ROWS[1:])):
        m,p,a,b = row
        n,v,c,d = next_row
        dm,dp,da = n-m,v-p,c-a
        check(dm > 0, "order")
        K = ((2-6*t*M)*r*r + 4*min(p,v)/3)*dm*dm
        K += Q(8,3)*min(m*dp,n*dp)*dm-2*da*dm+(dp/max(p,v))**2
        for j in (i,i+1):
            allowances[j] = max(allowances[j],-K/8)
    return allowances


# Enclose constants in rational intervals, with outward rounding.
scale = 10**27


def down(x):
    return Q((Q(x)*scale)//1,scale)


class Interval:
    def __init__(self, a=0, b=None):
        self.l = down(a)
        self.h = -down(-(a if b is None else b))

    def __add__(self, other):
        if isinstance(other, Poly):
            return NotImplemented
        y = box(other)
        return Interval(self.l+y.l, self.h+y.h)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.h,-self.l)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        if isinstance(other, Poly):
            return NotImplemented
        y = box(other)
        z = [a*b for a in (self.l,self.h) for b in (y.l,y.h)]
        return Interval(min(z),max(z))

    __rmul__ = __mul__


def box(x):
    return x if isinstance(x,Interval) else Interval(x)


@lru_cache(None)
def ex(s):
    """Constant exponential, bounded through degree 70 and a geometric tail."""
    s=Q(s)
    a=abs(s)
    check(a < 70, "exp argument")
    lower=sum(a**i/factorial(i) for i in range(71))
    upper=lower+a**71/factorial(71)/(1-a/72)
    if s<0:
        return Interval(1/upper,1/lower)
    return Interval(lower,upper)


@lru_cache(None)
def logbound(p):
    z=(p-1)/(p+1)
    check(abs(z)<1, "log domain")
    center=2*sum(z**k/k for k in range(1,80,2))
    err=2*abs(z)**81/(81*(1-z*z))
    return Interval(center-err,center+err)


class Poly:
    """Finite sums of c*x^i*E^j. E denotes either exp(width*x) or 1-x."""
    def __init__(self, c=0):
        self.terms=c if isinstance(c,dict) else {(0,0):box(c)}

    def __add__(self, other):
        out=dict(self.terms)
        for key,u in poly(other).terms.items():
            out[key]=out[key]+u if key in out else u
        return Poly(out)

    __radd__=__add__

    def __neg__(self):
        return Poly({k:-v for k,v in self.terms.items()})

    def __sub__(self,other):
        return self+(-other)

    def __rsub__(self,other):
        return other+(-self)

    def __mul__(self,other):
        out={}
        for (i,j),u in self.terms.items():
            for (k,l),v in poly(other).terms.items():
                key=i+k,j+l
                out[key]=out[key]+u*v if key in out else u*v
        return Poly(out)

    __rmul__=__mul__

    def __pow__(self,k):
        check(isinstance(k,int) and k>=0, "power")
        return Poly(1) if k==0 else self*(self**(k-1))

    def __truediv__(self,k):
        return self*(1/Q(k))


def poly(value):
    return value if isinstance(value,Poly) else Poly(value)


def E(j):
    return Poly({(0,j):Interval(1)})


x=Poly({(1,0):Interval(1)})


def bernstein(P,name,a=Q(0),b=Q(1)):
    """Sign of a univariate polynomial by Bernstein subdivision."""
    n=len(P)-1
    if a!=0 or b!=1:
        P=[(b-a)**j*sum(P[i]*comb(i,j)*a**(i-j) for i in range(j,n+1))
           for j in range(n+1)]
    den=lcm(*(u.denominator for u in P))
    A=[int(v*den)*factorial(i)*factorial(n-i) for i,v in enumerate(P)]
    B=[sum(comb(k,i)*A[i] for i in range(k+1)) for k in range(n+1)]

    def recurse(c,depth):
        if min(c)>0:
            return 1
        check(depth<40 and c[0]>0 and c[-1]>0,("Bernstein",name,depth,c[0]>0,c[-1]>0))
        left,right=[],[]
        for i in range(len(c)-1,-1,-1):
            left.append(c[0]<<i)
            right.append(c[-1]<<i)
            c=[u+v for u,v in zip(c,c[1:])]
        return recurse(left,depth+1)+recurse(right[::-1],depth+1)
    return recurse(B,0)


def ordinary(terms,shift):
    """Multiply by (1-x)^shift and lower every positive monomial coefficient."""
    p={}
    for (i,j),z in terms.items():
        j+=shift
        check(j>=0,"exponent")
        for k in range(j+1):
            p[i+k]=p.get(i+k,0)+z.l*comb(j,k)*(-1)**k
    return [p.get(i,Q(0)) for i in range(max(p)+1)]


def exponential(terms,width):
    """Lower polynomial for x in [0,1] by degree 18 Taylor enclosures."""
    n=18
    p={}
    for (i,j),z in terms.items():
        s=width*j
        check(abs(s)<=2,"range")
        for k in range(n+1):
            p[i+k]=p.get(i+k,0)+z.l*s**k/factorial(k)
        err=abs(z.l)*abs(s)**(n+1)/factorial(n+1)/(1-abs(s)/(n+2))
        p[i+n+1]=p.get(i+n+1,0)-err
    return [p.get(i,Q(0)) for i in range(max(p)+1)]


def estimates(y,q,F,W,Wq,region):
    """Lower bounds on H minus the scalar expression, in all mean ranges."""
    if region == 'left':
        G=q
        Wg=Wq
        dist=(F+lo)**2
        w2=(lo*lo-4*lo+Q("4.2")-5*q)**2
        delta=Poly(0)
    elif region == 'right':
        G=Poly(Q("2.17"))
        Wg=2*R*W
        dist=(F-hi)**2
        w2=25*q**2
        delta=q-Q("2.17")
    else:
        G=q
        Wg=Wq
        dist=(F+lo)**2 if region=="shoulder" else Poly(0)
        w2=(F**2+4*F+Q("4.2")-5*q)**2
        delta=Poly(0)
    cost=alpha*F**2+beta*delta**2+rho*dist+eta*w2+t*(1+eps)*D**2/4*delta
    U=F+r*(q-1)
    base=H+1+2*y-W-cost
    B=base+F**2-t*Wg
    for row,margin in zip(ROWS,ALLOW):
        m,p,a,b=row
        yield B-margin-r*r*(m-1)**2+logbound(p)-p*(q**2+2*m*m)/3-a*(q-m)-b*U+t*(G+m)*(F+r*(m-1))**2
    # m >= M. Use G+m_clipped >= 0 and Wg <= 2R W throughout.
    p=Q(".6")
    check(p>=pm,"last p")
    yield base+U**2/(1+3*r*r/2)+logbound(p)-(2+p)*q**2/3+(1-p)*2*M*M/3-2*t*R*W


def main():
    global ALLOW
    quadratic()
    ALLOW=interpolate()
    check(len(B)==len(WIDTH)+1 and len(ROWS)==25,"sizes")
    print("Positive definite six-variable form and interpolation allowances verified.",flush=True)

    b=B[0]
    start=F0-sum(w*(B[i]+B[i+1])/2 for i,w in enumerate(WIDTH[:25]))
    u=Q(-12)
    f=start-4*b
    check(f < -lo,"left clipping")
    y=Poly(u)-x
    q=Poly(Interval(0,ex(u).h))
    F=f-b*x
    W=Poly(b*b/2)
    Wq=q*W
    for i,P in enumerate(estimates(y,q,F,W,Wq,"left")):
        check(all(j==0 and v.l>0 for (k,j),v in P.terms.items()),("left",i))

    W0=Interval(b*b/2)
    V0=Interval(b*b/2)
    pieces=0
    for s,end in zip([Q(1)]*4+WIDTH,[b]*4+B[1:]):
        check(s>0 and 0< b <= end <= b*(1+s),("slope",u))
        k=(end-b)/s
        y=u+s*x
        q=ex(u)*E(1)
        F=f+b*s*x+k*s*s*x**2/2
        z=b+k*s*x
        W=((z-k)**2+k*k)/2+(W0-((b-k)**2+k*k)/2)*E(-1)
        V=((z-k/2)**2+k*k/4)/2+(V0-((b-k/2)**2+k*k/4)/2)*E(-2)
        Wq=q*V
        f1=f+(b+end)*s/2
        if u<-10:
            # If F < -lo, the untruncated square gives an upper bound.
            check(f1 < -4 and lo*lo-4*lo+Q("4.2")-5*ex(u+s).h>0,"shoulder")
            region="shoulder"
        else:
            check(f>=-lo and f1<=hi,"middle clipping")
            region="middle"
        check(ex(u+s).h<=R,"no upper clipping")
        for i,P in enumerate(estimates(y,q,F,W,Wq,region)):
            pieces+=bernstein(exponential(P.terms,s),(u,i))
        W0=((end-k)**2+k*k)/2+(W0-((b-k)**2+k*k)/2)*ex(-s)
        V0=((end-k/2)**2+k*k/4)/2+(V0-((b-k/2)**2+k*k/4)/2)*ex(-2*s)
        f,u,b=f1,u+s,end
        if u==0:
            check(f==F0,"value at zero")
        if u==Q("-.1"):
            check(f+r*(ex(u).h-1)<0 and ex(u).l>Q(".9"),"mean lower bound")
            check(W0.l>Q(".36262"),"curvature coefficient")
    check(u==Q(".45"),"final knot")
    print("Left tail and compact intervals verified. Bernstein pieces",pieces,flush=True)

    # For y >= u, define x=1-exp(u-y). The variable E stands for 1-x.
    # T(x) <= y by the Taylor series with positive coefficients.
    T=u+sum(x**j/j for j in range(1,21))
    q=ex(u)*E(-1)
    F=f+b*(E(-1)-1)
    W=b*b/6*E(-2)+(W0-b*b/6)*E(1)
    Wq=ex(u)*(b*b/4*E(-3)+(V0-b*b/4)*E(1))
    cut=Q(".28")
    check(Q("2.17") <= ex(u).l/(1-cut) <= ex(u).h/(1-cut) <= R,"right split")
    check(0<f<=f+b*cut/(1-cut)<hi,"right clipping")
    check(hi*hi+4*hi+Q("4.2")<=10*Q("2.17"),"square bound")
    right=0
    for kind,lo0,hi0,shift in (("middle",Q(0),cut,4),("right",cut,Q(1),2)):
        for i,P in enumerate(estimates(T,q,F,W,Wq,kind)):
            right+=bernstein(ordinary(P.terms,shift),(kind,i),lo0,hi0)
    print("Right tail verified. Bernstein pieces",right)
    print("PASS  H = 0.3765 and curvature coefficient = 0.36262")


if __name__ == "__main__":
    main()
