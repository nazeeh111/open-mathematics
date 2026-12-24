"""Direct lower and upper propagation at the calibrated two-slot example.

At an interior state use 1/20 throughout. No affine functions or tangents
are used. The comparison of costs uses the finite reciprocal estimates
in Section 3 of the two-choice paper, with the records checked in Lean.
"""
from fractions import Fraction as F

if not __debug__:
    raise SystemExit("enable assertions")

M = 158
H = 1 << 40
S = 10**12


def step(y, up):
    """Invert y=(158*t^157+19*(1+157*t^158))/20, y stored in units 1/S."""
    goal = (20*y-19*S)*H**M
    assert 0 <= goal and y <= M*S

    def numerator(i):
        return S*(158*H+19*157*i)*i**157

    a, b = 0, H
    while b-a > 1:
        c = (a+b)//2
        if numerator(c) <= goal:
            a = c
        else:
            b = c
    assert numerator(a) <= goal <= numerator(b)
    if up:
        return (-(-158*S*b**157//H**157), -(-157*S*b**158//H**158))
    return ((158*S*a**157)//H**157, (157*S*a**158)//H**158)


def play(k, m, y, up):
    if not k:
        return 0, 0
    if not m:
        return F(y, S), 0
    assert 20*y >= 19*S
    l, r = step(y, up)
    u, j = play(k-1, m, l, up)
    v, i = play(k, m-1, r, up)
    return (u+19*v)/20, i+j+1


def main():
    h160 = F(11921210716539060, 10**16)
    r = 1/(h160+F(1, 100*160**2))
    assert r > F(419, 500) > F(5, 6)
    tail = F(19, 20)**159 * F(179, 20)
    assert M*F(5, 6)*tail > F(1, 3) > 2*(1-r)
    print("The binomial tail at 1/20 forces a larger calibrated cutoff")
    lo, l = play(2, 32, 32*S, False)
    hi, h = play(2, 32, 32*S, True)
    assert l == h == 560
    assert F(3515736, 10**7) < lo <= hi < F(3515737, 10**7)
    assert lo-2*(1-r) > F(27, 1000)
    for x in (lo, hi):
        print("Payoff bound in trillionths", x*S//1, -(-x*S//1))
    print("Checked",l,"interior visits in each direction")


if __name__ == "__main__":
    main()
