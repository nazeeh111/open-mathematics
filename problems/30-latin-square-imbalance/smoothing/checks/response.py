"""Integrate the signed first variation by partitioning at every possible tie.

The independent Fourier evaluation uses a finite even trigonometric
polynomial. Floating point comparisons supplement the proof in the text.
"""
from math import sqrt, sin, cos, pi, gcd

alpha = (1-1/sqrt(3))/2
theta = alpha/2
twopi = 2*pi


def K(u, v):
    a, b = u*alpha % 1, v*alpha % 1
    return min(a, b)-a*b


def Y(x):
    return 2*min(x % 1, -x % 1)


def sign(x):
    return 1 if x % 1 < .5 else -1


def ratios(m):
    return [(u, v) for u in range(2, m+1) for v in range(1-u, u)
            if v and gcd(u, v) == 1]


def variation(u, v, F):
    # F[k] is the coefficient of each of the frequencies +k and -k.
    s, d = u+v, u-v

    def moment(j):
        return -sum(f*sin(twopi*d*theta*(k//j))/(k//j)
                    for k, f in F.items() if k and k % j == 0)/pi

    return 2*d*(moment(s)-moment(d))/(u*v)


def direct(u, v, F):
    cuts = {0., 1.}
    # Breaks of the branch signs, ties, and endpoints of the intervals.
    for j, h in [(2*u, 2*theta), (2*v, 2*theta), (u-v, 0), (u+v, 2*theta),
                 (u, 0), (u, -alpha), (v, 0), (v, -alpha)]:
        if j:
            for k in range(-abs(j), abs(j)+3):
                if 0 < (k-h)/j < 1:
                    cuts.add((k-h)/j)
    cuts = sorted(cuts)
    base = answer = 0.

    def antiderivative(a, z):
        return (F.get(0, 0)*z + sum(
            f*sin(twopi*k*(a*z+theta))/(pi*k*a) for k, f in F.items() if k))

    for i, j in zip(cuts, cuts[1:]):
        if abs(i-j) < 1e-13:
            continue
        x = (i+j)/2
        base += (j-i)*((u*x % 1 < alpha)-alpha)*((v*x % 1 < alpha)-alpha)
        sig = 1 if Y(u*x+theta) > Y(v*x+theta) else -1
        for a, delta in [(u, 1), (v, -1)]:
            inc = antiderivative(a, j)-antiderivative(a, i)
            answer += delta*sig*sign(a*x+theta)*inc
    return base, answer


def test():
    F = {0: -.62, 1: .5, 3: .8, 6: -1.42, 10: .6, 13: .2, 27: -.94}
    err = 0
    signed = ratios(24)
    for u, v in signed:
        c, t = direct(u, v, F)
        err = max(err, abs(c-K(u, v)/(u*v)), abs(t-variation(u, v, F)))
    assert err < 1e-10, err
    slope = direct(1, -1, {0: 1})[1]
    assert abs(slope-2/sqrt(3)) < 1e-13
    # Omitting the sign on v is detectable.
    u, v = 3, -2
    assert abs(direct(u, v, F)[0]-K(u, v)/abs(u*v)) > .01
    print("Signed rational tests", len(signed), "maximum discrepancy", err,
          "opposite-ratio slope", slope)


if __name__ == "__main__":
    test()
