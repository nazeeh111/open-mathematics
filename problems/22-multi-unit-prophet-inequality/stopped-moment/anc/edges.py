"""Check raw stopped sums on rational points of several aspect ratios.

The final diagonal is essential. Replacing it by the corresponding
unmodified recurrence diagonal reverses the test in one example.
"""
from fractions import Fraction as F
from math import comb, factorial


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def trial(n, m, d, e, r, v, modify=True):
    h, N = d+e, n+m
    require(m*d*h == 1 and n*e*h == 1 and r >= 2 and v >= 1, 'domain')
    p, q = F(n, N), F(m, N)
    z = v/(v+d*r)
    mass = comb(N, m)*p**n*q**m
    direct = sum(comb(N-j-1, n-1)*p**n*q**(m-j)*z**j for j in range(1, m+1))
    b = v-e*r
    t = [None]*5
    t[4] = F(2) if modify else r+5*d*b+4*h*v
    for j in reversed(range(4)):
        a = r+(j+1)*d*b+j*h*v
        t[j] = a+(j+1)*v*(1-(j+1)*d*h)*b/t[j+1]
    require(min(t) > 0, 'bad denominator')
    c = [1/t[0]]
    for i in range(1, 5):
        c.append(-b*c[-1]/t[i])

    def polynomial(y):
        total, f = 0, 1
        for i, coefficient in enumerate(c):
            if i:
                f *= y-i*d
            total += f*coefficient
        return total, f

    for j in range(1, m+1):
        y = j*d
        x, a = polynomial(y)
        step = (v+d*r)*(1-e*y)*x-v*(1-h*y)*polynomial(y+d)[0]
        require(step == d*(1+c[-1]*a*(r+b*y+4*h*v-t[4])), 'identity')
        if modify:
            require(step >= d, 'wrong sign')
    return h*direct, mass*v/t[0]


def discount(g, x):
    return sum(g**(i-1)*x**i/factorial(i) for i in range(1, 8))


def pair(i, j):
    k, m = j*j*(i*i+j*j), i*i*(i*i+j*j)
    D = F(i*j)
    d, e = D/m, D/k
    p = discount(d, F(27, 10)+e/2-3*d/10)
    q = discount(d+e, F(27, 10)-e*e-13*d/20)
    l, u = trial(k, m, d, e, p, F(1))
    f, g = trial(m, k, e, d, q, 1+d*q)
    require(l <= u and f <= g, 'boundary')
    if (k, m) == (5, 20):
        bad, wrong = trial(k, m, d, e, p, F(1), False)
        require(bad == l and wrong < l < u, 'insensitive test')
        print('Unmodified final diagonal rejected at k = 5, M = 20')
    return k+m


if __name__ == '__main__':
    pairs = [(i, j) for i in range(1, 5) for j in range(1, 5) if i+j > 2]
    total = sum(pair(i, j) for i, j in pairs)
    print('Rational budget pairs', len(pairs))
    print('Stopped boundary sums', 2*len(pairs))
    print('Mesh identities with modified final diagonal', total)
