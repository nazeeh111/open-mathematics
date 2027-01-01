"""Exact rational section integrals for the moving-center theorem.
The determinant uses S=|T|. All coordinates of the section centers
on the positive half are affine on each listed interval. Negative
heights are given by reflection. No random sampling is involved.
"""
from fractions import Fraction as F
from math import prod


def times(p, q):
    ans = [F(0)]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(q):
            ans[i+j] += x*y
    return ans


def determinant(rows):
    a = [list(row) for row in rows]
    ans = F(1)
    for i in range(len(a)):
        pivot = a[i][i]
        assert pivot>0
        ans *= pivot
        for j in range(i+1,len(a)):
            c = a[j][i]/pivot
            for k in range(i,len(a)):
                a[j][k] -= c*a[i][k]
    return ans


def integrate(cuts, widths, centers, scale2):
    """Positive side height in [0,1], covariance in isotropic section units.

    Each common radius is entered once per ambient section dimension.
    The true center is sqrt(scale2) times the input center.
    """
    n = len(widths)
    assert n == len(centers)
    mass = second = F(0)
    diag = [F(0)]*n
    mixed = [F(0)]*n
    means = [[F(0)]*n for _ in range(n)]
    for k,(left,right) in enumerate(zip(cuts,cuts[1:])):
        # Local coordinate u = t-left, endpoints encoded by values and slopes.
        dt = right-left
        def lines(values):
            return [(row[k],(row[k+1]-row[k])/dt) for row in values]
        h=lines(widths)
        c=lines(centers)
        p=[F(1)]
        for row in h:
            p=times(p,row)
        moments=[sum(a*dt**(i+j+1)/(i+j+1) for i,a in enumerate(p)) for j in range(3)]
        def pair(x,y):
            return sum(a*b for a,b in zip(times(x,y),moments))
        t=(left,F(1))
        mass+=moments[0]
        second+=pair(t,t)
        for i in range(n):
            diag[i]+=pair(h[i],h[i])
            mixed[i]+=pair(c[i],t)
            for j in range(n):
                means[i][j]+=pair(c[i],c[j])
    R=[[(means[i][j]-mixed[i]*mixed[j]/second)*scale2/mass for j in range(n)]
       for i in range(n)]
    for i in range(n):
        R[i][i]+=diag[i]/mass
    ratio=3*second*determinant(R)/mass**3
    upper=3*second*prod(R[i][i] for i in range(n))/mass**3
    assert 0<ratio<=upper
    return ratio,upper


def report(name, result, interval):
    ratio,upper=result
    a,b=interval
    assert a < ratio <= upper < b, name
    low=int(10**8*ratio)
    high=int(10**8*upper)+1
    assert F(low,10**8)<=ratio<=upper<F(high,10**8)
    print(name, low, "<= ratio x 10^8 <= diagonal bound x 10^8 <", high)


def test():
    s=F(6,25)
    assert 31**25>6**3*25**25
    def retained(L,kappa):
        r=F(2,L)
        return 1-(1+kappa/2)*r*(1+s)/(s*(1+r))
    assert retained(24,F(3)) == F(1,156)
    assert retained(23,F(3))<0
    assert retained(15,F(17,15))>0
    print("retained axis fraction, boxes", retained(24,F(3)),
          "15-ball", retained(15,F(17,15)))
    cuts=[F(0),F(1,5),F(3,5),F(1)]
    # Three slopes for u=1-h, with changes of 1/4 and 1/4.
    def drops(t):
        return (t/8,max(F(0),t-cuts[1])/4,max(F(0),t-cuts[2])/4)
    def profile(a):
        return [1-a*sum(drops(t)) for t in cuts]
    def motion(a,i):
        return [a*sum((-1)**((i>>j)&1)*v for j,v in enumerate(drops(t))) for t in cuts]
    # At t=0 the center slopes are unrestricted. At both interior
    # knots the center slopes change by exactly the width slope loss.
    for n in (24,25):
        scale=[F(1) if n==24 else 1+F(i,2400) for i in range(n)]
        mx=max(scale)
        umax=sum(drops(F(1)))
        assert isinstance(umax,F)
        assert mx*umax<1
        assert 24*mx*(1-umax)<=n*(1-mx*umax)
        h=[profile(a) for a in scale]
        c=[motion(a,i) for i,a in enumerate(scale)]
        ans=integrate(cuts,h,c,F(3))
        report("moving "+str(n)+"-box",ans,(F(1,2),F(1)))
    # Common radius, all the motion along a single diameter.
    n=15
    h=[profile(F(1)) for _ in range(n)]
    c=[motion(F(1),5)]+[[F(0)]*len(cuts) for _ in range(n-1)]
    report("moving 15-ball",integrate(cuts,h,c,F(17)),(F(1,2),F(1)))
    # Equality must survive independent linear shears.
    h=[[F(1)]*len(cuts) for _ in range(3)]
    c=[[i*t for t in cuts] for i in (0,-4,7)]
    assert integrate(cuts,h,c,F(3))==(1,1)
    # A parallelogram with a nonuniform axis is outside the spread
    # hypothesis. Its single changing width contributes 100 percent.
    c=[[max(F(0),2*t-1) for t in (F(0),F(1,2),F(1))]]
    h=[[1-x for x in c[0]]]
    assert integrate([F(0),F(1,2),F(1)],h,c,F(3))==(1,1)
    print("sheared product and single-bend parallelogram both at equality")


if __name__=="__main__":
    test()
