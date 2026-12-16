"""Independent mean-value test for the stopped-moment inequality.

Intervals enclose each partial derivative on the whole rectangle.
Only the final value uses the midpoint. There is no affine remainder
arithmetic, and subdivisions may have unequal side lengths.
"""
from collections import Counter

U = 10**15


def demand(test, message):
    if not test:
        raise ArithmeticError(message)


class I:
    __slots__ = ('lo', 'hi')

    def __init__(self, lo, hi):
        self.lo, self.hi = lo, hi

    def __add__(self, t):
        return I(self.lo+t.lo, self.hi+t.hi)

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __sub__(self, t):
        return I(self.lo-t.hi, self.hi-t.lo)

    def __mul__(self, t):
        a, b, c, d = self.lo, self.hi, t.lo, t.hi
        return I(min(a*c, a*d, b*c, b*d)//U, -(-max(a*c, a*d, b*c, b*d)//U))

    def inv(self):
        if self.lo <= 0:
            raise ZeroDivisionError
        return I(U**2//self.hi, -(-U**2//self.lo))

    def mag(self):
        return max(abs(self.lo), abs(self.hi))


zero, one = I(0, 0), I(U, U)


class Diff:
    __slots__ = ('f', 'x', 'y')

    def __init__(self, f, x=zero, y=zero):
        self.f, self.x, self.y = f, x, y

    def __add__(self, t):
        return Diff(self.f+t.f, self.x+t.x, self.y+t.y)

    def __sub__(self, t):
        return Diff(self.f-t.f, self.x-t.x, self.y-t.y)

    def __mul__(self, t):
        return Diff(self.f*t.f, self.f*t.x+self.x*t.f, self.f*t.y+self.y*t.f)

    def inv(self):
        g = self.f.inv()
        return Diff(g, -(g*g*self.x), -(g*g*self.y))


def margin(d, e):
    def size(a, b=1):
        z = I(a*U//b, -(-a*U//b))
        return Diff(z) if isinstance(d, Diff) else z
    o = size(1)
    h = d+e
    left = size(27, 10)-size(3, 10)*d+size(1, 2)*e
    right = size(27, 10)-size(13, 20)*d-e*e

    def factor(x):
        z = o
        for i in range(7, 1, -1):
            z = o+x*z*size(1, i)
        return z

    def edge(p, q, w, v):
        b = v-q*w
        pv = p*b
        t = size(2)
        for j in range(4, 0, -1):
            f = size(j)
            a = w+f*pv+size(j-1)*v*h
            t = a+(o-p*h*f)*b*v*f*t.inv()
        return v*t.inv()

    s = left*factor(left*d)
    t = right*factor(right*h)
    total = edge(d, e, s, o)+edge(e, d, t, o+d*t)
    c = size(3053, 20000)+e*(size(47, 400)-size(3, 200)*e)-d*(
        size(1, 10)*e+size(103, 1000)*d)
    a = d*h
    b = e*h
    loss = size(1, 12)*(a+b-d*e)-size(1, 120)*(a*a*a+b*b*b)
    entropy = size(1, 2)-loss
    z = entropy-loss+c*(left+right-e*entropy)
    poly = o
    for i in range(11, 0, -1):
        poly = o-(poly*z)*size(1, i)
    return poly-total*size(399, 1000)


def replay():
    hist = Counter()
    least = U
    todo = [(0, U//2, 0, U//2)]
    while todo:
        l, r, a, b = todo.pop()
        if 4*(l+a)*max(l, a) > U**2:
            hist['empty'] += 1
            continue
        x, y = (l+r)//2, (a+b)//2
        dx, dy = r-x, b-y
        demand(dx > 10 and dy > 10, 'unresolved box')
        try:
            slopes = margin(Diff(I(l, r), one), Diff(I(a, b), zero, one))
            gx, gy = slopes.x.mag()*dx, slopes.y.mag()*dy
            if slopes.f.lo > 0:
                gap = slopes.f.lo
            else:
                val = margin(I(x, x), I(y, y))
                gap = val.lo+(-(gx+gy)//U)
            if gap > 0:
                hist['accepted'] += 1
                least = min(least, gap)
                continue
            divide_x = gx > gy
        except ZeroDivisionError:
            divide_x = dx > dy
            hist['divisor refinement'] += 1
        if divide_x:
            todo.extend(((l, x, a, b), (x, r, a, b)))
        else:
            todo.extend(((l, r, a, y), (l, r, y, b)))
    print('Accepted rectangles', hist['accepted'])
    print('Excluded rectangles', hist['empty'])
    print('Refinements for a division', hist['divisor refinement'])
    print('Lower bound on the smallest difference', least, '/', U)


if __name__ == '__main__':
    replay()
