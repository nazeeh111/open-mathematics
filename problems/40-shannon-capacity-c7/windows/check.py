#!/usr/bin/env python3
"""Exact arithmetic checks for the window calculation. Python 3.11 or newer."""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations
from math import comb, gcd


def check(ok, what):
    if not ok:
        raise ValueError(what)


def polynomial(x):
    return x**3 + 2*x**2 - x - 1


@cache
def isolate(bits):
    # Positive derivative on [4/5,81/100]. No rational root by the root test.
    left, right = Fraction(4, 5), Fraction(81, 100)
    check(polynomial(left) < 0 < polynomial(right), 'initial root interval')
    for _ in range(bits):
        mid = (left+right)/2
        if polynomial(mid) < 0:
            left = mid
        else:
            right = mid
    return left, right


class F:
    """(a+b*e+c*e^2)/d reduced modulo e^3+2e^2-e-1."""
    def __init__(self, a, b=0, c=0, d=1):
        check(d != 0, 'zero denominator')
        g = gcd(a, b, c, d)*(1 if d > 0 else -1)
        self.v = a//g, b//g, c//g, d//g

    def __neg__(self):
        a,b,c,d = self.v
        return F(-a,-b,-c,d)

    def __add__(self, other):
        a,b,c,d = self.v
        x,y,z,w = field(other).v
        return F(w*a+d*x, w*b+d*y, w*c+d*z, d*w)

    __radd__ = __add__

    def __sub__(self, other):
        return self+(-other)

    def __rsub__(self, other):
        return other+(-self)

    def __mul__(self, other):
        a,b,c,d = self.v
        x,y,z,w = field(other).v
        # e^3=1+e-2e^2 and e^4=-2-e+5e^2
        h,j = b*z+c*y,c*z
        return F(a*x+h-2*j, a*y+b*x+h-j, a*z+b*y+c*x-2*h+5*j, d*w)

    __rmul__ = __mul__

    def inverse(self):
        a,b,c,d = self.v
        # Columns of multiplication by the numerator are u, u*e and u*e^2.
        u,v,w = (a,b,c), (c,a+c,b-2*c), (b-2*c,b-c,a-2*b+5*c)
        x = v[1]*w[2]-v[2]*w[1]
        y = u[2]*w[1]-u[1]*w[2]
        z = u[1]*v[2]-u[2]*v[1]
        inv = F(d*x,d*y,d*z,a*x+c*y+(b-2*c)*z)
        check(inv*self == 1, 'inverse')
        return inv

    def __truediv__(self, other):
        return self*field(other).inverse()

    def __rtruediv__(self, other):
        return other*self.inverse()

    def __pow__(self, n):
        if n < 0:
            return self.inverse()**(-n)
        result, value = F(1), self
        while n:
            if n & 1:
                result *= value
            n //= 2
            if n:
                value *= value
        return result

    def __eq__(self, other):
        return self.v == field(other).v

    def __lt__(self, other):
        a,b,c,d = (self-other).v
        if b == c == 0:
            return a < 0
        bits = 32
        while True:
            lo,hi = isolate(bits)
            lower = a+min(b*lo,b*hi)+min(c*lo**2,c*hi**2)
            upper = a+max(b*lo,b*hi)+max(c*lo**2,c*hi**2)
            if upper < 0 or lower > 0:
                return upper < 0
            bits *= 2

    def __le__(self, other):
        return self == other or self < other

    def __gt__(self, other):
        return field(other) < self

    def __ge__(self, other):
        return field(other) <= self


def field(x):
    if isinstance(x, F):
        return x
    if isinstance(x, int):
        return F(x)
    raise TypeError(type(x))


e = F(0,1)
c = (e+1)/2
p = c/(1+c)
theta = 7*p
r = 2*p
b = 1-r
B = e+2
f = 1/B
D = (F(1),F(0),e,f)


def distance(a, d):
    return min((a-d) % 7, (d-a) % 7)


def constants():
    # cos(6*pi*j/7) by the multiple-angle recurrence.
    cos = [F(1),-c]
    for _ in range(2,8):
        cos.append(-2*c*cos[-1]-cos[-2])
    check(cos[7] == 1, 'period of cosine')
    for j in range(7):
        check((c+cos[j])/(1+c) == D[distance(j,0)], 'cycle kernel')
    check(1+2*e+2*f == theta, 'row sum')
    check(0 < b < 1 and 0 < e < B/theta < 1 and 6*e < 5, 'parameter order')
    a0,a1 = b*e/(1-r*e), b*B/(theta-r*B)
    check(1741875 < a0*10**7 < 1741876, 'first threshold')
    check(2205953 < a1*10**7 < 2205954, 'second threshold')
    check(9495 < e*theta/B*10**4 < 9496, 'retained fraction')
    check(122 < 701*a0 < 123 and 154 < 701*a1 < 155, 'free dimensions')
    check(31*r**700 < 1, 'clique mass')
    u = (e+f)*(1-r**700)/(700*b)
    check(31*u < 1 < 32*u, 'clique row')
    check(max(D[distance(0,i)]+D[distance(0,i+1)] for i in range(1,6)) == e+f,
          'edge disjoint from one letter')
    print('cubic field, cycle kernel, thresholds, 121 and 153 free, 31 cliques passed')


def letter_probabilities():
    law = [(frozenset((a+2*i)%7 for i in range(j)),prob/7)
           for j,prob in ((2,1-e),(3,e)) for a in range(7)]
    check(sum(w for _,w in law) == 1, 'letter law')
    for T,w in law:
        check(w > 0 and all(distance(x,y) >= 2 for x,y in combinations(T,2)), 'letter support')
    joint = {}
    for x in range(7):
        for y in range(7):
            freq = sum((w for T,w in law if x in T and y in T),F(0))
            j = distance(x,y)
            check(joint.setdefault(j,freq) == freq, 'translation symmetry')
            check(freq == B/7*(1 if j == 0 else e*D[j]), 'letter marginal or pair')
    return joint


def shuffle(n,k):
    ell = n-k
    counts = [Counter() for _ in range(k+1)]
    for free in combinations(range(n),k):
        counts[0][ell] += 1
        for i,j in enumerate(free,1):
            counts[i][n-1-j-(k-i)] += 1
    mu = []
    tilt = []
    chi = (k+1)/(k+1+b*ell)
    for i,cnt in enumerate(counts):
        if i > 0:
            formula = {h:comb(k-i+h,k-i)*comb(i-1+ell-h,i-1) for h in range(ell+1)}
            check(cnt == formula, 'shuffle enumeration')
        vec = [cnt[h]*r**h for h in range(ell+1)]
        mu.append(sum(vec)/comb(n,k))
        cdf = [F(0)]
        for v in vec:
            cdf.append(cdf[-1]+v/sum(vec))
        check(cdf[-1] == 1, 'normalization')
        if i:
            check(all(x<=y for x,y in zip(tilt[-1],cdf,strict=True)), 'quantile coupling')
            check(mu[-2] <= chi*mu[-1], 'shuffle ratio')
        tilt.append(cdf)
    check(mu[-1] <= chi and chi*theta <= B, 'last probability and window')
    return chi,mu,tilt


def verify_window(n,k,integer=False):
    """Compare every pair type via two distinct probability calculations."""
    ell = n-k
    chi,mu,tilt = shuffle(n,k)
    rho = sigma = min(F(1),e/chi)
    if integer:
        # Find the largest integer admitted by the stated sufficient condition.
        lo,hi = 0,7**n
        while lo+1 < hi:
            mid = (lo+hi)//2
            if mid <= rho*theta**n:
                lo = mid
            else:
                hi = mid
        check(lo >= 6, 'integer range')
        rho,sigma = lo/theta**n,(lo-1)/(theta**n-1)
        check(1+sigma*(theta**n-1) == lo == rho*theta**n, 'integral row sum')
    s = [rho*theta**k*r**ell]+[sigma*theta**(k-i)*mu[i]/e for i in range(1,k+1)]
    letter = letter_probabilities()
    # Work from the leaves upward using the unconditioned two-letter probabilities.
    q = s[k]
    check(0 < q <= 1, 'last level')
    branch = {}
    for i in range(k,0,-1):
        keep = s[i-1]/(B*s[i])
        check(0 < keep <= 1, 'node retention')
        pair = [keep*letter[d]*q*q for d in range(1,4)]
        q = keep*letter[0]*q
        branch[i] = [None]+[j/q for j in pair]
    check(q/(2**ell) == rho*p**n, 'leaf marginal')
    # For w disagreements among the constrained letters, count all h-subsets
    # covering them and use independent edge draws only on those positions.
    labels = {}
    for i in range(1,k+1):
        for w in range(ell+1):
            labels[i,w] = sum((tilt[i][h+1]-tilt[i][h])*comb(ell-w,h-w)
                              /(comb(ell,h)*2**h) for h in range(w,ell+1))
    # Direct first-difference law. With t differences the last n-j slots
    # contain the other t-1 differences, in uniformly random positions.
    masses = {t:sum(comb(h,t-1)*p**h for h in range(t-1,n))/(t*comb(n,t))
              for t in range(1,n+1)}
    types = 0
    for ds in combinations_with_replacement(range(4),k):
        splits = Counter()
        for order in permutations(ds):
            for i,d in enumerate(order,1):
                if d:
                    splits[i,d] += 1
                    break
        for w in range(ell+1):
            t = w+sum(bool(d) for d in ds)
            if t == 0:
                continue
            direct = sigma*masses[t]*sum(D[d] for d in ds if d)
            tree = F(0)
            if splits:
                tree = sum(num*branch[i][d]*labels[i,w] for (i,d),num in splits.items())
                tree /= sum(splits.values())
            check(tree == direct, ('pair law',n,k,ds,w))
            types += 1
    print(f'n={n} k={k} integral={integer} shuffles={comb(n,k)} off-diagonal types={types} passed')


if __name__ == '__main__':
    constants()
    for n,k in ((14,1),(14,2),(18,2),(18,3),(24,4)):
        verify_window(n,k)
    verify_window(18,3,integer=True)
