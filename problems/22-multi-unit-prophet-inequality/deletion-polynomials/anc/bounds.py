"""Integer upper bounds and rational constants for the free deletion cost.

Run with Python 3, without dependencies. No floating point is used.
"""
from fractions import Fraction as F
from math import comb, factorial, prod


def require(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


def location(M, R, Q, i):
    """Adjacent mesh subpoints bounding (M-1)(i/(MR))^(M/(M-1))."""
    n, m = M*R, M-1
    threshold = pow(m*R*Q, m) * pow(i, M)
    factor = pow(n, M)
    lo, hi = max(i-R, 0)*Q, i*Q
    while hi-lo > 1:
        j = (lo+hi)//2
        if pow(j, m)*factor <= threshold:
            lo = j
        else:
            hi = j
    require(0 <= lo < hi <= i*Q and hi-lo == 1, "subcell")
    require(pow(lo, m)*factor <= threshold < pow(hi, m)*factor, "power")
    return (lo,) if pow(lo, m)*factor == threshold else (lo, hi)


def envelope(M, R=128, Q=2**20, H=2**40):
    n = M*R
    require(H % R == 0, "inexact initialization")
    edges = [location(M, R, Q, i) for i in range(1, n+1)]
    values = [j*(H//R) for j in range(n+1)]
    checks = 0
    for b in range(1, M+1):
        new = [0]
        for i, pair in enumerate(edges, 1):
            best = 0
            for j in pair:
                left, a = divmod(j, Q)
                D = (R-i)*Q+j
                require(D >= 0 and 0 <= left < n, "negative weight or invalid index")
                num = D*new[-1]+(Q-a)*values[left]+a*values[left+1]
                upper = (num+D+Q-1)//(D+Q)
                require((upper-1)*(D+Q) < num <= upper*(D+Q), "rounding")
                best = max(best, upper)
                checks += 1
            new.append(best)
        values = new
    U = F(values[-1], H)
    # U < (359/2500) ((M-69/100)/sqrt(M)+73/1000)
    z = U / F(359, 2500) - F(73, 1000)
    excess = (M-F(69, 100))**2 - M*z**2
    require(z >= 0 and excess > 0, "root inequality")
    return values[-1], checks, excess


def constants():
    # Machin's formula, alternating series.
    def atan(n, k):
        return sum(F((-1)**j, (2*j+1)*n**(2*j+1)) for j in range(k))
    lo = 16*atan(5, 6)-4*atan(239, 3)
    hi = 16*atan(5, 7)-4*atan(239, 2)
    require(F(314159, 100000) < lo < hi < F(314160, 100000), "pi")
    require(F(359, 2500)**2 < F(7, 108)/hi, "lower constant")
    for q, bound in [(8, F(3, 10000)), (9, F(31, 25000)), (10, F(1, 500))]:
        require((F(15265, 100000)-bound)**2 > F(7*(q+1), 108*q)/lo,
                "decrease")
    require(F(3, 20)**2 < F(7*11, 108*10)/hi, "square root")
    require((F(15265, 100000)-F(1, 400))**2 < F(7*11,108*10)/hi, "small M")
    # 0.06 < c0 = log(4/pi)/4 < 0.061.
    def es(t, k):
        return sum(t**j / factorial(j) for j in range(k))
    t = F(6, 25)
    require(es(t, 6)+t**6/factorial(6)/(1-t/7) < 4/hi, "exponent lower")
    require(es(F(61, 250), 6) > 4/lo, "exponent upper")
    require(F(1, 16)-F(1, 360*4) > F(61, 1000), "Stirling")
    require(F(7, 9*12)-F(1, 360) > F(61, 1000), "one exceptional index")
    m = 28
    def integral(j):
        return sum(F(comb(j, i)*m**i*factorial(i+1),
                     prod((j+1)*m+3+h for h in range(i+2)))
                   for i in range(j+1))
    lower = F(m**3, m+1)*(integral(2)-integral(3))
    require(lower > F(33, 500), "variance correction")
    print("L(29) =", lower)
    def I(j):
        return sum(F(comb(j, i)*(-1)**i*factorial(i),
                     factorial(i-k)*(i+1)**(k+1))
                   for i in range(j+1) for k in range(i+1))
    B2, B3, B4 = I(2), 3*I(4)-2*I(3), 6*I(4)-20*I(5)+15*I(6)
    d = (2+B4/B2-(B3/B2)**2)/(24*B2)-F(1, 14)
    require(B2 == F(7, 54) and F(55397454, 10**8) < d < F(55397455, 10**8),
            "asymptotic coefficients")
    print("B2, B3, B4 =", B2, B3, B4)
    print("Second coefficient =", d)


def falsification():
    """Lower bounds on the limiting premiums by explicit small steps."""
    M, R, H = 7, 4096, 2**40
    N = M*R
    ell = [0]+[location(M, R, 1, i)[0] for i in range(1, N)]
    old = [i*(H//R) for i in range(N+1)]
    require(H % R == 0, "inexact initial condition")
    for b in range(1, M+1):
        row = [0]
        for i in range(N):
            d = R-i+ell[i]+1
            require(d >= 1 and 0 <= ell[i] <= i, "infeasible step")
            jump = ((d-1)*row[i]+old[ell[i]])//d
            row.append(max(row[i], jump, old[max(i+1-R, 0)]))
        old = row
    v = F(old[-1], H)
    # pi > 3.14159 makes the proposed upper bound smaller than this test.
    t = v**2-F(7*M, 108)/F(314159, 100000)*(1-F(3, 5*M))**2
    require(t > 0, "stronger correction was not falsified")
    print("M = 7, lower numerator (denominator 2^40)", old[-1])
    print("Squared excess over the proposed 3/5 correction exceeds", t)


def finite_control():
    """A feasible finite policy with strictly interior actions."""
    M, R, H = 7, 8192, 2**40
    n = M*R
    ell = [0]+[location(M, R, 1, i)[0] for i in range(1,n)]
    old = [i*(H//R) for i in range(n+1)]
    require(H % R == 0, "initialization")
    for _ in range(M):
        row = [0]
        for i, j in enumerate(ell):
            den = 4096*(R-i+j+1)
            require(0 <= j <= i and den > 4095, "control")
            row.append(((den-4095)*row[-1]+4095*old[j])//den)
        old = row
    print("Strictly interior policy with", n, "slots, lower numerator", old[-1])
    require(old[-1] > 382560567823, "finite witness")


def main():
    constants()
    falsification()
    finite_control()
    print("M   upper numerator (denominator 2^40)   endpoint checks")
    rows = []
    for M in range(2, 29):
        u, count, excess = envelope(M)
        print(M, u, count)
        rows.append((excess, M, count))
    print("Endpoints checked", sum(t[2] for t in rows))
    print("Smallest squared margin", min(rows)[0], "at M =", min(rows)[1])


if __name__ == "__main__":
    main()
