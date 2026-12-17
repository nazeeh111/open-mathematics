"""Rational witnesses for an upper bound on the integrated quantile.

No approximation of either prophet or of the short online optimum.
The long online value is bounded below by an explicit rule.
"""
from fractions import Fraction as F
from math import comb


def require(test, msg):
    if not test:
        raise ArithmeticError(msg)


def capped(n, k, p):
    return sum(comb(n, i)*min(k, i)*p**i*(1-p)**(n-i) for i in range(n+1))


def short(n, k, c):
    # The atoms occur at 0,1,2. Decisions optimize for this fixed law.
    v = [F(0)]*(k+1)
    for _ in range(n):
        v = [F(0)]+[sum(w*max(v[j],x+v[j-1]) for x,w in
                          [(0,c),(1,1-2*c),(2,c)]) for j in range(1,k+1)]
    return v[k]


def density(a, b):
    norm = a*comb(a+b-1,a)
    return [(a-1+j, norm*(-1)**j*comb(b-1,j)) for j in range(b)]


def hinge(s, x, m, M):
    # Integral of min(x,s[x+(1-x)B]), B ~ Beta(m,M-m).
    if s <= x:
        return s*(x+(1-x)*F(m, M))
    r = x*(1-s)/(s*(1-x))
    below = sum(h*r**(i+2)/((i+1)*(i+2)) for i,h in density(m,M-m))
    return x-s*(1-x)*below


def supply_hinge(s, k, n, N):
    # Integrate the two branches in x explicitly. All exponents
    # of 1-x after multiplying by the beta density are nonnegative.
    m, M = n-k, N-k
    norm = k*comb(N-1,k)
    def I(a, b, u):
        require(a >= 0 and b >= 0, 'negative exponent')
        return sum((-1)**j*comb(b,j)*u**(a+j+1)/(a+j+1) for j in range(b+1))
    r = I(k,M-1,s)
    for i,h in density(m,M-m):
        r -= h*s*((1-s)/s)**(i+2)*I(k+1+i,M-i-2,s)/((i+1)*(i+2))
    r += s*(I(k,M-1,F(1))-I(k,M-1,s))
    r += s*F(m,M)*(I(k-1,M,F(1))-I(k-1,M,s))
    return N*norm*r


def run(k, n, N):
    m, M = n-k, N-k
    delta = F(N-n, M)
    a = delta/(2*N*N)
    c = a*N*(N-1)*(a/2)**(N-1)/(4*n*(n-1))
    require(0 < c < a < F(1,2), 'radius')
    require(2*n*(n-1)*c < a*N*(N-1)*(a/2)**(N-1), 'explicit region')
    P = sum(capped(n,k,s) for s in (c, 1-c))
    V = short(n,k,c)
    for s in (c,1-c):
        require(capped(n,k,s)==supply_hinge(s,k,n,N), 'prophet identity')
    require(V <= k+(n-1)*c <= P+n*(n-1)*c*c*2, 'short bound')
    p, q = a, 1-a
    def new(x):
        return sum(hinge(s,x,m,M) for s in (c,1-c))
    require(new(p) >= p+c*(F(m,M)-a), 'low')
    require(new(q) >= q+c*(1-2*a), 'high')
    # On the first unintended decision switch to taking the
    # required number of later observations, each of mean one.
    v = F(0)
    for j in range(1,k+1):
        v = new(q)+q*v+(1-q)*j
    for _ in range(M-1):
        v = new(p)+p*(k-1)+(1-p)*v
    require(v >= k+c*(n-F(m,M)-N*N*a), 'policy')
    require(v >= V+c*delta/2, 'gap')
    require(v/P > V/P, 'individual comparison')
    return (v-V)/c


def main():
    count = 0
    for N in range(3, 13):
        for n in range(2, N):
            for k in range(1, n):
                run(k, n, N)
                count += 1
    print('All',count,'triples with 1 <= k < n < N <= 12 passed.')
    print('Verified both beta hinge integrals per triple, the short')
    print('Bellman optimum and a concrete longer policy.')


if __name__ == '__main__':
    main()
