"""No floating point. Verify the sector templates for two unit circles.

Intervals are inclusive rational pairs. Angles are represented by their
unit vectors. The exceptional equalities are analytic consequences of
the definition of d0, documented in small.md.
"""
from dataclasses import dataclass
from fractions import Fraction as Q
from math import isqrt
import json


def require(ok, *detail):
    if not ok:
        raise ValueError(detail)


@dataclass(frozen=True)
class Box:
    lo: Q
    hi: Q

    def __post_init__(self):
        require(type(self.lo) is Q and type(self.hi) is Q and self.lo <= self.hi)

    def __add__(self, y):
        b = box(y)
        return Box(self.lo+b.lo, self.hi+b.hi)

    __radd__ = __add__

    def __neg__(self):
        return Box(-self.hi, -self.lo)

    def __sub__(self, y):
        return self+(-box(y))

    def __rsub__(self, y):
        return box(y)+(-self)

    def __mul__(self, y):
        b = box(y)
        r = [x*z for x in (self.lo, self.hi) for z in (b.lo, b.hi)]
        return Box(min(r), max(r))

    __rmul__ = __mul__

    def half(self):
        return self*Q(1, 2)


def box(x):
    if isinstance(x, Box):
        return x
    require(isinstance(x, (int, Q)))
    return Box(Q(x), Q(x))


def root(x):
    z = box(x)
    require(z.lo >= 0)
    n = 10**50
    return Box(Q(isqrt(z.lo*n*n//1), n), Q(isqrt(z.hi*n*n//1)+1, n))


def conj(u):
    return (u[0], -u[1])


def plus(u, v):
    a,b = u
    c,d = v
    return (a*c-b*d, a*d+b*c)


def minus(u, v):
    return plus(u, conj(v))


def unit(c):
    return (box(c), root(1-box(c)*c))


E = unit(1)
K = unit(Q(1, 2))
J = unit(0)
A30 = unit(root(3).half())


def half_angle(u):
    return (root((1+u[0]).half()), root((1-u[0]).half()))


A15 = half_angle(A30)
A75 = half_angle(A15)  # 7.5 degrees


def angle(n):
    v = E
    for _ in range(n):
        v = plus(v, A75)
    return v


def small_angles(d):
    # a = 30 - arcsin(d/2), gamma = arccos((1+d)/2)
    t = box(d).half()
    a = minus(A30, (root(1-t*t), t))
    gamma = unit((1+box(d)).half())
    return [a, minus(K, gamma), gamma, minus(K, a), plus(K, a)]


def contact(d, v, w):
    # squared length between x(s) and y(t), minus one
    x = box(d)-v[0]-w[0]
    y = v[1]-w[1]
    return x*x+y*y-1


def threshold():
    low = Q('0.630119219646955')
    high = Q('0.630119219646956')
    def test(d):
        a,b,g,c,w = small_angles(d)
        return contact(d,c,b)
    require(test(low).lo>0, "lower root endpoint")
    require(test(high).hi<0, "upper root endpoint")
    return Box(low, high)


def verify(large):
    dstar = threshold()
    D = Q(2,5)
    if large:
        data = small_angles(dstar) + [J, angle(16),angle(19),angle(22)]
        lower, upper = D, dstar.hi
    else:
        data = [angle(i) for i in (1,4,6,8,11,14,17,19,22)]
        lower, upper = Q(0), D
    pts = data + [conj(u) for u in reversed(data)]
    at = lambda i: pts[(i-1)%18]
    records = {'strict':0,'center':0,'algebraic':0,'perturb':0}
    perturb = {3:1,4:1,5:1,14:-1,15:-1,16:-1} if large else {}
    for i in range(1,19):
        u = at(i)
        # Every consecutive step is positive and below 45 degrees.
        w = minus(at(i+1),u)
        require(w[1].lo>0 and w[0].lo>Q(71,100), i,w)
        for k in (2,4):
            v = minus(at(i+k),u)
            if large and k==4 and i in (1,14,15,16,17,18):
                # Differences 60 by construction. They increase strictly
                # under the prescribed common positive infinitesimal.
                require(v[0].lo<=Q(1,2)<=v[0].hi)
                require(perturb.get((i+k-1)%18+1,0)>perturb.get(i,0))
                records['perturb']+=1
            elif k==2:
                require(v[0].lo>Q(1,2), i,v)
            else:
                require(v[0].hi<Q(1,2), i,v)
        # For lower, the angle is <180 since the sum of the first
        # four increments and the fifth is checked directly by sine.
        for k in (5,7):
            v = at(i+k)
            w = minus(v,u)
            # Seven steps total < 315. At exactly 180, H is smaller.
            if k==7 and w[1].hi<0:
                records['strict']+=1
                continue
            a,b = u[0]+v[0], u[1]+v[1]
            def polynomial(d):
                return (a-d)*(a-d)+b*b-1
            if k==5:
                require(w[1].lo>0, i,k,w)
                if large and 14<=i<=18:
                    require(a.lo>upper)
                    z = polynomial(dstar)
                    require(z.lo<=0<=z.hi)
                    records['algebraic']+=1
                else:
                    # Minimum over d is bounded by independent distances
                    # from the intervals for a and b to [lower,upper] and 0.
                    x = max(lower-a.hi, a.lo-upper, Q(0))
                    y = max(b.lo, -b.hi, Q(0))
                    require(x*x+y*y>1, i,k,x,y)
                    records['strict']+=1
            else:
                # If the gap is exactly 180 the same strict test works.
                require(polynomial(upper).hi<0, i,k)
                if not large and i==15:
                    # At s=-60,t=60 the polynomial d(d-2) is negative
                    # throughout 0<d<=2/5.
                    require(a.lo<=1<=a.hi and b.lo<=0<=b.hi)
                    records['center']+=1
                else:
                    require(polynomial(lower).hi<0, i,k)
                    records['strict']+=1
    return records


if __name__=='__main__':
    d = threshold()
    print(json.dumps({'root':[str(d.lo),str(d.hi)], 'first':verify(False),
                      'second':verify(True)},indent=2))
