"""Auxiliary rational estimates and assembly of the discrete inequalities."""
from fractions import Fraction as F
from math import isqrt, factorial
from pathlib import Path
import sys
if not __debug__:
    raise SystemExit('enable assertions')

def poly(x,n):
    return sum(x**j/factorial(j) for j in range(n+1))

def lower(x):
    return F(isqrt((x*10**24).numerator//(x*10**24).denominator),10**12)

def upper(x):
    return lower(x)+F(1,10**12)

def entropy():
    # The Poisson and binomial tilts of scale at least 24.
    b,c=F(27,10),F('0.1518')
    s=F('0.7982')*(F('0.333')+b/(8*576))+F('0.000304')
    assert s<F('0.2666')
    assert s*F(501,500)<poly(-F(1,2)-2*b*c,25)
    assert s*F(129,128)<poly(-F(1,2)-2*b*F('0.1506'),25)
    assert 501**2*(160000-579)>500**2*160000
    assert F(580*(160000-580),160000)>576
    assert 129**2*64>128**2*65
    assert 2*F(1,poly(F(27),45))<4*F(1,10**12)

def normal():
    for d,a,sigma,j,c,r in [(90,F(1),F('.05'),F('.056'),F('.20'),F('.13')),
                             (63,F('.054'),F('.04'),F('.041'),F('.027'),F('.023'))]:
        h=F(1,d)
        b=1+3*h
        z=1-a*b*(h/sigma)**2
        assert z>0
        p=F(399,1000)
        # Vertex bound on x*(1+3ab*(1-x)) over the unit interval.
        cap=(1+3*a*b)**2/(12*a*b) if 3*a*b>1 else F(1)
        assert j>=cap*F('.243')/6
        assert p*(F(1,24)+a*b/4)<=r
        assert p*b*(F(1,24)+a*b/4+a*b/(8*lower(z**3)))<=c
        q=p/(2*sigma)+j*h/sigma**2+r*h*h/sigma**3
        assert q<6
        # w^2 integral bound and log term.
        assert 1+F(d*d,6*(d*d-1))+F(d*d,9*(d*d-1)**2)<F(6,5)
        V=sigma**2+b*(F(7,54)+F(6,5)*h*h)
        t=F(401,100) if d==90 else F(446,100)
        assert V<sigma**2*poly(t,40)
        assert 6*poly(-10+9/(2*(1-3*h)),40)<3*F('.011')
        price=p*upper(V)+j*h*t+2*c*h*h/sigma+F('.011')*h
        assert price<F('.1516')
        print('Normal estimate', d, 'upper in billionths', (price*10**9).__ceil__())
    for minM,frac in [(2400,F('.965')),(5600,F('.946'))]:
        assert F('.1518')*lower(frac)>F('.145835')+F('.004509')*24/lower(F(minM))+F('.0001')
    assert F('.054')*F('.946')*160000>90**2
    assert F(4096*(160000-4096),160000)>63**2

def data(path):
    return [tuple(map(int,x.split())) for x in Path(path).read_text().splitlines()]

def gate(long,mesh):
    trials=data(long)
    assert len(trials)==575
    for i,(k,T,p,v,A,c) in enumerate(trials,1):
        assert i==k and 800<=T<=160000 and p>v>=0 and c==(k*(p-v)*10**9)//p
    nextrow=5
    gaps=[]
    for a,b,R,T,val,err,fee,w in data(mesh):
        assert nextrow==a<=b<=4095 and b*2<=a*3
        assert 100<=R<=250 and 500<=T<=1600
        assert min(val,err,fee)>=0 and val+err+fee==w
        for k in range(a,b+1):
            x=upper(F(k))
            delta=upper(2+F(54,k))*((2*x+1)*upper(F(5))+F(2,3))/(2*(160000-k))+F(1,10**6)
            C=(F(trials[k-1][-1],10**9)/x if k<=575 else
               F('.1518')*lower(1-F(k,160000)))
            gap=C-F(w,2**36)-delta
            assert gap>F(46,100000),(k,float(gap))
            gaps.append((gap,k))
        nextrow=b+1
    assert nextrow==4096
    gap,k=min(gaps)
    print("All 4091 capacity tests pass. Least gap at",k,"exceeds",int(gap*10**9),"billionths.")

if __name__=='__main__':
    entropy()
    normal()
    if len(sys.argv)>1:gate(*sys.argv[1:])
