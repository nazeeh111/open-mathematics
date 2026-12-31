"""Exact obstruction to minimizing the entropy gap of every slab at an endpoint."""
from fractions import Fraction as Q

DELTA = Q(1,100)
END = Q(1,2)


def section(t):
    # At x=t≥0, 0≤z≤1, y in [0,min(1-DELTA*z,1-t)] in one octant.
    # Split at z=min(1,t/DELTA), then integrate 1,x²,y²,z².
    r = min(Q(1),t/DELTA)
    h = 1-t
    d = DELTA
    area = h*r+(1-r)-d*(1-r**2)/2
    second_y = (r*h**3 + ((1-d*r)**4-(1-d)**4)/(4*d))/3
    second_z = h*r**3/3+(1-r**3)/3-d*(1-r**4)/4
    return area,t**2*area,second_y,second_z


def integrate(left,right):
    # Boole's rule is exact on each side of DELTA (degree at most 4).
    rows = [section(left+(right-left)*i/4) for i in range(5)]
    return [sum(x*y for x,y in zip(vals,[7,32,12,32,7]))*(right-left)/90 for vals in zip(*rows)]


def ratio(t):
    if t == 0:
        area,_,y,z = section(Q(0))
        return 12**2*y*z/(16*area**4)
    values = integrate(Q(0),min(t,DELTA))
    if t > DELTA:
        values = [a+b for a,b in zip(values,integrate(DELTA,t))]
    volume,x,y,z = values
    return 12**3*x*y*z/(64*volume**5)


if __name__ == "__main__":
    mid = Q(1,200)
    for t in (Q(0),mid,DELTA,END):
        if not isinstance(ratio(t),Q):
            raise ArithmeticError("inexact result")
        print(t,ratio(t),float(ratio(t)))
    if not max(ratio(Q(0)),ratio(END)) < ratio(mid) < 1:
        raise ArithmeticError("no strict interior improvement")
