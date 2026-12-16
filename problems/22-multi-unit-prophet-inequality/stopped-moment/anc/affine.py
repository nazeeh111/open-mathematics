"""Affine proof of the two-variable comparison. All rounded
coefficients have common integer denominator S. Python 3.8+.
"""
from collections import Counter
from typing import NamedTuple

S = 10**14
marks = Counter()
smallest = 10*S


class Jet(NamedTuple):
    c: int
    x: int = 0
    y: int = 0
    err: int = 0

    def width(self):
        return abs(self.x)+abs(self.y)+self.err

    def lower(self):
        return self.c-self.width()

    def __add__(self, z):
        return Jet(self.c+z.c, self.x+z.x, self.y+z.y, self.err+z.err)

    def __sub__(self, z):
        return Jet(self.c-z.c, self.x-z.x, self.y-z.y, self.err+z.err)

    def __mul__(self, z):
        return Jet(self.c*z.c//S, (self.x*z.c+self.c*z.x)//S,
                   (self.y*z.c+self.c*z.y)//S,
                   (abs(self.c)*z.err+abs(z.c)*self.err+self.width()*z.width())//S+4)

    def inv(self):
        if self.lower() <= 0:
            raise ArithmeticError
        t = Jet(S*S//self.c)
        r = unit-t*self
        a = t*(unit+r)
        return Jet(a.c, a.x, a.y, a.err+(abs(r.c)+r.width())**2//self.lower()+1)


unit = Jet(S)


def n(i):
    return Jet(S*i)


def q(i, j):
    return Jet(S*i//j, 0, 0, 1)


def series(x, start, length):
    v = unit
    for i in reversed(range(start, start+length)):
        v = unit+(x*q(1, i))*v
    return v


def edge(d, e, r, v):
    t = n(2)
    h, b = d+e, v-e*r
    for j in reversed(range(4)):
        t = r+n(j+1)*d*b+n(j)*h*v+n(j+1)*(unit-n(j+1)*d*h)*b*v*t.inv()
    return t.inv()


def cube(x):
    return x*(x*x)


def test(d, e):
    h = d+e
    x = q(27, 10)+(q(1, 2)*e-q(3, 10)*d)
    y = q(27, 10)-e*e-q(65, 100)*d
    c = q(15265, 100000)+(q(1175, 10000)*e-q(15, 1000)*(e*e)-
                          q(1, 10)*(d*e)-q(103, 1000)*(d*d))
    a = (d*h+e*e)*q(1, 12)-cube(h)*(cube(d)+cube(e))*q(1, 120)
    z = q(1, 2)-n(2)*a+(x+y-e*(q(1, 2)-a))*c
    g = series(n(0)-z, 1, 11)
    r = x*series(d*x, 2, 6)
    w = y*series(h*y, 2, 6)
    v = unit+d*w
    return (g-q(399, 1000)*(edge(d, e, r, unit)+v*edge(e, d, w, v))).lower()


def visit(i, j, m):
    global smallest
    if 4*(i+j)*max(i, j) > m*m:
        marks[0] += 1
        return
    t, u = divmod(S, 2*m)
    if u:
        raise ArithmeticError('mesh')
    try:
        slack = test(Jet((2*i+1)*t, t), Jet((2*j+1)*t, 0, t))
    except ArithmeticError:
        slack = -1
    if slack > 0:
        marks[m] += 1
        smallest = min(smallest, slack)
        return
    if m >= 512:
        raise ArithmeticError((i, j, m, slack))
    for a in range(2):
        for b in range(2):
            visit(2*i+a, 2*j+b, 2*m)


if __name__ == '__main__':
    visit(0, 0, 2)
    print('Excluded', marks.pop(0))
    print('Accepted', sum(marks.values()))
    for key in sorted(marks):
        print('Width 1/%d' % key, marks[key])
    print('Smallest certified slack', smallest, '/', S)
