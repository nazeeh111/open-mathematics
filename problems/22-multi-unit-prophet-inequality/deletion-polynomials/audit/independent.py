"""Independent interval calculation using another subdivision.

Do not import the archive verifier. Separate upper bounds on the next
weight and reward give a second proof for the exceptional budgets.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt


def integer_root(a, e):
    z = 1 << ((a.bit_length()+e-1)//e)
    while z > 0:
        y = ((e-1)*z+a//(z**(e-1)))//e
        if y >= z:
            break
        z = y
    if z**e > a or a >= (z+1)**e:
        raise ValueError("root bracket")
    return z


def upper(n):
    # r subintervals per unit, s subintervals per interpolation cell.
    r, s, h = 150, 10**9, 15*10**14
    m = n-1
    size = n*r
    A, B = (m*r*s)**m, size**n
    edges = []
    for i in range(1, size+1):
        j = integer_root((A*i**n)//B, m)
        assert min(j, (r-i)*s+j) >= 0
        edges.append((j//s, j%s, (r-i+1)*s+j))
    old = [i*(h//r) for i in range(size+1)]
    assert h%r == 0
    for _ in range(n):
        row = [0]
        for l,t,d in edges:
            a,b = old[l],old[l+1]
            cap = max(s*a+(b-a)*t, s*a+(b-a)*(t+1))
            # Bound the change from the preceding entry, taking the
            # larger denominator if the change is negative.
            diff = cap-s*row[-1]
            row.append(row[-1]-((-diff)//(d+int(diff < 0))))
        old = row
    lower_root = Q(isqrt(n*10**20), 10**10)
    target = Q(1436, 10000)*(lower_root-Q(69, 100)/lower_root+Q(73, 1000))
    gap = target-Q(old[-1], h)
    if gap <= 0:
        raise ArithmeticError(n)
    return gap


@lru_cache(None)
def moment(i, j):
    if not j:
        return Q(1, i+1)
    return (moment(i,j-1)-moment(i+1,j-1))*j/(i+j+1)


def constants():
    a,b,c,d,e = [moment(0,j) for j in range(2,7)]
    s, t = 3*c-2*b, 6*c-20*d+15*e
    coef = (2+t/a-(s/a)**2)/(24*a)-Q(1,14)
    assert coef == Q(894194837206061519, 1614144280000000000)
    # Expand the unshifted powers of z in r^2(1-r)(1-z).
    m, n = 28, 29
    L = Q(0)
    for i, a1 in [(m,n),(n,-m)]:
        for j, b1 in [(m,n),(n,-m)]:
            for k, c1 in [(0,1),(m,-n),(n,m)]:
                p = i+j+k+m+3
                L += Q(a1*b1*c1, p*(p+1))
    L *= Q(m**3, n)
    assert L == Q(884393944,13211962335)
    print("Moments and lower integral agree", coef, L)


def lower():
    # Different mesh and lower positive increments, also rounding down
    # the success probability. Zero moves are allowed at each cell.
    n, m, r, H = 7, 6, 5120, 10**14
    N = n*r
    assert H%r == 0
    j = 0
    edges = []
    B, A = N**n, (m*r)**m
    for i in range(N):
        while B*(j+1)**m <= A*i**n:
            j += 1
        assert B*j**m <= A*i**n < B*(j+1)**m
        edges.append((j, H//(r-i+j+1)))
    v = [i*(H//r) for i in range(N+1)]
    for _ in range(n):
        w = [0]
        for i, (j, p) in enumerate(edges):
            a = w[-1]
            w.append(max(v[max(i+1-r,0)], a + max(v[j]-a,0)*p//H))
        v = w
    value = Q(v[N],H)
    assert value**2 > Q(7*n,108)/Q(314159,100000)*(1-Q(3,5*n))**2
    print("M = 7 alternative lower bound", value)


if __name__ == "__main__":
    constants()
    lower()
    outcomes = [(upper(M), M) for M in range(2,29)]
    print(len(outcomes), "upper bounds pass. Least strict margin and its budget", min(outcomes))
