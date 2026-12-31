"""Rational lower and upper certificates for two choices of colour per band.

The data control two linear supports, one for each complementary height.
Only integer numerators, rational fractions, and integer roots are used.
See wave.md for the reduction and error bounds.
"""
from fractions import Fraction as Q
from pathlib import Path
import json
from compass import S, exact, check, plus, minus, mul, root, scale

ZERO, ONE, TWO = map(exact,range(3))
THREE_QUARTERS = scale(ONE,3,4)
HALF = scale(ONE,1,2)


def box(q):
    return scale(ONE,q.numerator,q.denominator)


def absolute_max(A):
    return Q(max(abs(A[0]),abs(A[1])),S)


def enclosure(A):
    return Q(A[0],S),Q(A[1],S)


def cos_sin(v):
    # |v|<=.03, degree 16/17, first omitted terms bound the remainders.
    w = mul(v,v)
    C, P = ONE, ONE
    for j in range(8,0,-1):
        C=minus(ONE,scale(mul(C,w),1,(2*j)*(2*j-1)))
        P=minus(ONE,scale(mul(P,w),1,(2*j)*(2*j+1)))
    eps=S//10**41
    # .03^18/18! < 10^-41, as is .03^19/19!.
    return plus(C,(-eps,eps)), plus(mul(P,v),(-eps,eps))


def shifted_angle(t,cs):
    # cos, sin of arcsin(t)-lambda.
    c=root(minus(ONE,mul(t,t)))
    x,y=cs
    return plus(mul(c,x),mul(t,y)),minus(mul(t,x),mul(c,y))


def costs(t,price,double):
    v=box(t)
    cs=cos_sin(box(price))
    ca,sa=shifted_angle(v,cs)
    cb,sb=shifted_angle(minus(THREE_QUARTERS,v),cs)
    u=minus(HALF,v)
    if double:
        # For the extra term use the half sum of the old angle
        # and arcsin(1/2-t).
        c2=minus(mul(ca,root(minus(ONE,mul(u,u)))),mul(sa,u))
        ca=root(scale(plus(ONE,c2),1,2))
        sa=root(scale(minus(ONE,c2),1,2))
    intercept=minus(plus(sa,sb),THREE_QUARTERS)
    if double:
        intercept=plus(intercept,minus(sa,u))
    return intercept,ca,sa,cb,sb


def pi_bounds():
    # Machin's identity with rational alternating bounds.
    def arc(q):
        a=sum(Q((-1)**i,(2*i+1)*q**(2*i+1)) for i in range(22))
        return a, a+Q(1,45*q**45)
    a,b=arc(5)
    c,d=arc(239)
    return 16*a-4*d,16*b-4*c


def fmt(q,up=False,digits=22):
    n=-((-q)*10**digits//1) if up else q*10**digits//1
    h,l=divmod(abs(n),10**digits)
    return ('-' if n<0 else '')+str(h)+'.'+str(l).zfill(digits)


def certify(data):
    split=Q(data["split"])
    X=Q(data["halfwidth"])
    check(Q(1,4)<split<Q(3,8) and Q(9,10)<X<1)
    panels = [(Q(1,4),split,True),(split,Q(3,8),False)]
    check(len(data["slopes"])==2 and type(data["scale"]) is int and data["scale"]>0)
    target=box(2*X)
    mean=Q(0)
    total=ZERO
    err=Q(0)
    residual=Q(0)
    cells=0
    for (lo,hi,double),p in zip(panels,data["slopes"]):
        check(len(p)>=2 and all(type(k) is int for k in p))
        price=[Q(k,data["scale"]) for k in p]
        n=len(p)-1
        step=(hi-lo)/n
        check(step<=Q(1,15000))
        cells+=n
        knots=[]
        for j,u in enumerate(price):
            t=lo+step*j
            check(abs(u)<Q(3,100))
            if j:
                check(-2*step<=u-price[j-1]<=0)
            g,ca,sa,cb,sb=costs(t,u,double)
            # Comparison a <= arcsin(.5-t) is equivalent to
            # lambda >= arcsin(t)-arcsin(.5-t).
            diff=minus(sa,minus(HALF,box(t)))
            check(diff[1]<=0 if double else diff[0]>=0)
            # The maximum change between consecutive knots is
            # < 4/15000 for each sine and cosine.
            check(90*S//100 < ca[0] <= ca[1] < 98*S//100)
            check(87*S//100 < cb[0] <= cb[1] < 94*S//100)
            check(30*S//100 < sb[0] <= sb[1] < 49*S//100)
            D=absolute_max(minus(target,plus(ca,cb)))+3*step**2
            residual=max(residual,D)
            knots.append(g)
        val=ZERO
        for j,(u,v) in enumerate(zip(price,price[1:])):
            t=lo+step*(2*j+1)/2
            mid=costs(t,(u+v)/2,double)[0]
            val=plus(val,plus(plus(knots[j],knots[j+1]),scale(mid,4)))
            mean+=step*(u+v)/2
        total=plus(total,scale(val,step.numerator,6*step.denominator))
        err+=1500*n*step**5/2880
    check(residual<=Q(2,10**8))
    A,B=enclosure(total)
    A-=err
    B+=err
    check(mean>0)
    pl,pu=pi_bounds()
    # Lower bound for every width x in [.9,1], upper bound for the
    # explicit wall at X. G_zz <= 4 on the range used for the second wall.
    low=4*(2*mean+min(A,10*A/9))/pu
    high=4*(2*mean+(B+2*residual**2/8)/X)/pl
    check(Q(40771451703,10**16)<low<=high<Q(40771451705,10**16))
    check(245269*high<1<245270*low)
    return dict(cells=cells,halfwidth=str(X),residual_bound=fmt(residual,True),
                simpson_error=fmt(err,True),intercept=[fmt(A),fmt(B,True)],
                lower=fmt(low),upper=fmt(high,True),placement_budget=245269)


if __name__=="__main__":
    name=Path(__file__).with_name("wall.json")
    print(json.dumps(certify(json.loads(name.read_text())),indent=2))
