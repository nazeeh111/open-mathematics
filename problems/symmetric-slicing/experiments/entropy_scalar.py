#!/usr/bin/env python3
"""Rational check of the scalar inequality in T. Laarhoven, Lemma 18.

The two numerical tables are from Sec. 6.4, pp. 20–21, by Thijs Laarhoven
(transcribed as integers, https://hexagonmath.org/pdf/2612.01886v3#page=20,
CC BY 4.0, https://creativecommons.org/licenses/by/4.0/).
This implementation uses polynomial lower bounds in Bernstein form.
It checks the one-variable certificate and its interpolation in the mean.
It does not check any transport identity or regularity theorem.
Run with Python 3.9+ and no dependencies.
"""
from fractions import Fraction as Q
from functools import cache
from math import comb, factorial, lcm


# Table units are 10^-7. Columns in the second table are m, a, p, d, v.
B = [Q(x, 10**7) for x in (
    1311740, 1429650, 1512010, 1634248, 1783575,
    1988688, 2114203, 2260159, 2436705, 2646162,
    2912454, 3068318, 3241467, 3439985, 3663375,
    3924751, 4069430, 4224070, 4391313, 4572042,
    4767569, 4979691, 5209772, 5460135, 5731214,
    6027352, 6320779, 6638921, 6985472, 7359994,
    7768442,
)]
ROWS = [tuple(Q(x, 10**7) for x in row) for row in (
    (  9000000,         0,  12285740,  -7962760,     90000),
    (  9300000,  -5531069,  10953895,  -1094923,     11631),
    (  9400000,  -6036340,  10563228,   -586029,      2938),
    (  9500000,  -6400139,  10236035,   -244661,        65),
    (  9525000,  -6449214,  10187289,   -200868,        31),
    (  9550000,  -6458551,  10177179,   -192912,        33),
    (  9600000,  -6479538,  10153443,   -175428,        33),
    (  9650000,  -6495286,  10134457,   -162935,        33),
    (  9700000,  -6518964,  10102123,   -145791,        33),
    (  9750000,  -6537102,  10075442,   -133566,        33),
    (  9800000,  -6550331,  10054170,   -125527,        33),
    (  9850000,  -6571400,  10016340,   -114434,        31),
    (  9900000,  -6589378,   9978213,   -107187,        31),
    (  9937500,  -6596769,   9961103,   -105014,        22),
    (  9975000,  -6631252,   9881827,    -94825,       138),
    ( 10050000,  -6704172,   9721977,    -72603,      1073),
    ( 10200000,  -6852120,   9412176,    -26218,      5800),
    ( 12000000,  -8670109,   6582571,    654266,    345807),
    ( 16000000, -15432910,   3449352,   4694941,   3096563),
)]
ELL = Q("0.1154824")
C = Q("0.688279")
M = Q(8, 5)
ETA = Q("0.1813")
ROUND = 10**24
ORDER = 16
WIDTH = [Q(4, 5)]*5 + [Q(2, 5)]*5 + [Q(1, 5)]*5 + [Q(1, 10)]*10 + [Q(9, 100)]*5


def check(cond, msg):
    if not cond:
        raise ArithmeticError(msg)


def floor_q(x):
    return Q((x * ROUND) // 1, ROUND)


def ceil_q(x):
    return -floor_q(-x)


@cache
def exp_bounds(x):
    """Bound exp(x) by the order-64 series at |x| and a geometric tail."""
    a = abs(Q(x))
    check(a < 66, "exponential series range")
    lo = sum(a**i / factorial(i) for i in range(65))
    hi = lo + a**65 / factorial(65) / (1 - a/66)
    if x < 0:
        lo, hi = 1/hi, 1/lo
    return floor_q(lo), ceil_q(hi)


def half_log_lo(p):
    """atanh((p-1)/(p+1)), with an absolute remainder bound."""
    check(p > 0, "log domain")
    z = (p-1)/(p+1)
    return floor_q(sum(z**i/i for i in range(1, 80, 2)) - abs(z)**81/(81*(1-z*z)))


# Polynomials are lists in increasing powers. All their coefficients are rational.
def add(*polys):
    result = [Q(0)] * max(map(len, polys))
    for poly in polys:
        for i, a in enumerate(poly):
            result[i] += a
    return result


def mul(p, q):
    result = [Q(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            result[i+j] += a*b
    return result


def scale(a, poly):
    return [a*x for x in poly]


def lower_scale(pair, poly):
    """Coefficientwise lower product when the scalar is in the interval pair."""
    lo, hi = pair
    return [min(lo*a, hi*a) for a in poly]


def positive(poly, label):
    """Prove strict positivity on [0,1], returning the leaf count."""
    check(all(isinstance(a, Q) for a in poly), ("nonrational coefficient", label))
    n = len(poly)-1
    # Scale all Bernstein coefficients by n! times a common denominator.
    den = lcm(*(a.denominator for a in poly))
    nums = [int(den*a)*factorial(j)*factorial(n-j) for j, a in enumerate(poly)]
    bern = [sum(comb(i, j)*nums[j] for j in range(i+1)) for i in range(n+1)]

    def recur(b, depth):
        if min(b) > 0:
            return 1
        check(depth < 40 and b[0] > 0 and b[-1] > 0, ("failed positivity", label, depth))
        # De Casteljau at 1/2. Rescale both children by the same 2^n factor.
        left, right = [], []
        for k in range(n, -1, -1):
            left.append(b[0] << k)
            right.append(b[-1] << k)
            b = [a+c for a, c in zip(b, b[1:])]
        return recur(left, depth+1) + recur(right[::-1], depth+1)

    return recur(bern, 0)


def check_interpolation():
    """Linear choices of a,p,d. Keep the exact cubic part in m."""
    m, a, p, _, _ = ROWS[0]
    check(m == Q(9, 10) and a == 0 and p*m*m/3 >= 2*ELL**2*(1-(m-1)**2),
          "mean between zero and first row")
    check(ROWS[-1][0] == M, "right endpoint")
    leaves = 0
    for i, (r, s) in enumerate(zip(ROWS, ROWS[1:])):
        m, a, p, _, v = r
        m1, a1, p1, _, v1 = s
        dm, da, dp = m1-m, a1-a, p1-p
        check(dm > 0 and min(v, v1, p, p1) > 0, ("row range", i))
        # The lower bound on F is v+(v1-v)x + x(1-x)(A+Bx).
        # The log contribution follows from concavity of log p + p²/(2 max(p,p1)²).
        A = 2*ELL**2*dm**2 + da*dm + (p*dm**2 + 2*m*dp*dm + dp*dm**2)/3
        A += dp**2/(4*max(p, p1)**2)
        Bx = dp*dm**2/3
        leaves += positive([v, v1-v+A, Bx-A, -Bx], ("mean interpolation", i))
    return leaves


def tests():
    """Each test is D+u-Theta+A(H-S)^2+J H+(L+N H) exp(u)+R exp(2u)."""
    for m, a, p, d, v in ROWS:
        D = C - 2*ELL**2*(m-1)**2 - a*m - d*ELL - p*m*m/3 + half_log_lo(p) - v
        yield D, Q(2), Q(0), d, a+d*ELL, Q(0), -p/6
    # m >= M. With p=7/10, a=-2m/3-4 ell²(m-1), d=4 ell(m-1), discard
    # q/3*(t-m-6 ell*g(t)/q)^2 and replace the remaining positive m² by M².
    p = Q(7, 10)
    q = 1 + 6*ELL**2
    D = C + (1-p)*M*M/3 + half_log_lo(p)
    yield D, 2/q, ELL, Q(0), -4*ELL**2/q, 4*ELL/q, 2*ELL**2/q-(2+p)/6


def exp_term(z, poly):
    """Lower polynomial for poly(x)*exp(z*x), 0<=x<=1 and -1<=z<=2."""
    z = Q(z)
    check(-1 <= z <= 2 and ORDER % 2 == 0, "Taylor range")
    t = [z**i/factorial(i) for i in range(ORDER+1)]
    # For z<0 the order-even sum is an upper bound and the next odd sum is lower.
    # For z>=0 use a geometric majorant for the positive remainder.
    first = z**(ORDER+1)/factorial(ORDER+1)
    rem = first if z < 0 else first/(1-z/(ORDER+2))
    return add(mul(poly, t), [Q(0)]*(ORDER+1) + [min(Q(0), c*rem) for c in poly])


def piece(u, w, h, theta, b, end_b, cases):
    """One affine piece of b, with local variable x=(log t-u)/w."""
    r = (end_b-b)/w
    check(0 <= r <= b and b > 0, ("monotonicity and concavity", u))
    H = [h, w*b, r*w*w/2]
    V = [(b-r)**2+r*r, 2*(b-r)*r*w, (r*w)**2]
    # Theta = V + (theta_start - V(0))*exp(-w*x).
    exp_u = exp_bounds(u)
    theta_term = exp_term(-w, [V[0]-theta[1]])
    leaves = 0
    for i, (D, A, S, J, L, N, R) in enumerate(cases):
        X = add(H, [-S])
        q = lower_scale(exp_u, add([L], scale(N, H)))
        r2 = lower_scale(exp_bounds(2*u), [R])
        low = add([D+u, w], scale(-1, V), theta_term, scale(A, mul(X, X)), scale(J, H),
                  exp_term(w, q), exp_term(2*w, r2))
        leaves += positive(low, ("knot piece", u, i))
    prod = [(a-V[0])*e for a in theta for e in exp_bounds(-w)]
    next_theta = floor_q(sum(V)+min(prod)), ceil_q(sum(V)+max(prod))
    return sum(H), next_theta, leaves


def left_tail(h, b, cases):
    """Below -12 use x=-12-u>=0 and exp(u)<=exp(-12)."""
    H = [h, -b]
    e = exp_bounds(Q(-12))[1]
    for i, (D, A, S, J, L, N, R) in enumerate(cases):
        X = add(H, [-S])
        k = add([L], scale(N, H))
        check(max(k) <= 0 and R <= 0, ("left signs", i))
        low = add([D-12-b*b+R*e*e, -1], scale(A, mul(X, X)), scale(J, H), scale(e, k))
        check(min(low) > 0, ("left tail", i))


def right_tail(u, h, theta, b, cases):
    """Multiply by y² for y=exp(u-log t). Set x=1-y and bound -log y below."""
    y = [Q(1), Q(-1)]
    yy = mul(y, y)
    E = exp_bounds(u)
    YH = [h, b-h]  # y*H(log t)
    logs = [Q(0)] + [Q(1, i) for i in range(1, 21)]
    leaves = 0
    for i, (D, A, S, J, L, N, R) in enumerate(cases):
        X = add(YH, scale(-S, y))
        low = add(mul(yy, add([D+u], logs)), [-b*b/3], scale(b*b/3-theta[1], mul(yy, y)),
                  scale(A, mul(X, X)), scale(J, mul(YH, y)),
                  lower_scale(E, add(scale(L, y), scale(N, YH))),
                  lower_scale(exp_bounds(2*u), [R]))
        leaves += positive(low, ("right tail", i))
    return leaves


def negative_control(h, theta_lower):
    """Use t=1 to rule out a smaller c with exactly the same test data."""
    m, a, p, d, _ = ROWS[13]
    check(m == Q("0.99375"), "control row")
    # log(p)/2 <= -half_log_lo(1/p). At t=1 the two functions h and g coincide.
    upper = (Q("0.688275") - theta_lower + 2*h*h - 2*ELL**2*(m-1)**2
             + a*(1-m) + d*h - p*(2*m*m+1)/6 - half_log_lo(1/p))
    check(upper < -Q(7, 10**7), "negative control")


def main():
    test_set = list(tests())
    check((len(B), len(WIDTH), len(ROWS)) == (31, 30, 19), "table size")
    mean_leaves = check_interpolation()
    h0 = Q("0.0687220") - sum(WIDTH[i]*(B[i]+B[i+1])/2 for i in range(25))
    u, h, b = Q(-12), h0-4*B[0], B[0]
    theta = b*b, b*b
    left_tail(h, b, test_set)
    leaves = 0
    tilt_ok = normalized = False
    for w, end in zip([Q(1)]*4+WIDTH, [b]*4+B[1:]):
        h, theta, count = piece(u, w, h, theta, b, end, test_set)
        leaves += count
        b, u = end, u+w
        if u == Q(-1, 10):
            tilt_ok = h+ELL*(exp_bounds(u)[1]-1) < 0 and theta[0] > ETA
        if u == 0:
            normalized = h == Q("0.0687220")
            negative_control(h, theta[0])
    check(normalized, "normalization")
    check(tilt_ok, "tilt")
    check(u == Q(9, 20), "last knot")
    right_leaves = right_tail(u, h, theta, b, test_set)
    print(f"Mean interpolation used {mean_leaves} Bernstein leaves on 18 intervals.")
    print(f"Compact range used {leaves} Bernstein leaves for 20 tests on 34 pieces.")
    print(f"Tails used 20 left quadratics and {right_leaves} right Bernstein leaves.")
    print(f"PASS for (29) with c={C}, eta={ETA}. Negative control rejected.")


if __name__ == "__main__":
    main()
