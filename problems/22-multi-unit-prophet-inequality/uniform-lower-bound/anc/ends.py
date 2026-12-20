"""Check the rational constants and seven affine certificates and the finite domain.
All calls to grid.terms construct the rows afresh by integer arithmetic.
"""
from fractions import Fraction as F
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise SystemExit("enable assertions")


def pair():
    assert 2*13*14*2 > 3*15**2
    # The linear remainder at M=13 has positive derivative thereafter.
    assert 2*13-8 > 0
    # Degree 13 truncation for exp(2.3).
    total = term = F(1)
    for j in range(1, 14):
        term *= F(23, 10*j)
        total += term
    assert total*F(1003, 10000) > 1
    pooled = F(841, 1000)*F(1003, 10000)*F(106, 100)
    assert pooled < F(895, 10000)
    q = F(655, 1000)
    threshold = F(23, 10)*q + F(5, 2)*q*q
    assert threshold < F(11, 1000)*256
    floor = ((F(14, 5)-q)*F(319, 1000) - F(47, 100)**2
             - F(727, 2000) - F(895, 10000))*F(5, 14)
    assert floor > F(36, 10000) and F(36, 25)**2 > 2
    print("Two selections, tangent intercept and surplus", threshold, floor)


def large():
    assert F(69, 10000) - F(32, 100*73) > F(1, 400)
    assert F(9, 40)**2 > F(1, 20)
    assert 4*F(69, 1000)*(F(143773, 10**6)-F(69, 1000)) > F(399, 1000)**2*F(7,54)
    for x in (F(0), F(9,40)):
        coeff = F(11, 100)*x - F(69, 1000)
        bound = F(8877, 10**6) - F(103,1000)*x*x + coeff/44
        assert coeff < 0 and bound > F(1, 400)
        print("Ray endpoint and lower bound", x, bound)
    # Derivative estimates for the two secants.
    assert 15015 - 11750 - 5400//4 == 1915
    assert 1915*4 > 7000
    assert 15015 > 5400//4


def affine():
    grid = run_path(str(Path(__file__).resolve().with_name("grid.py")))
    values = (509616983053, 530704103884, 550945795161, 570442504295,
              589348808409, 607609481282, 625393334187)
    for m, c in enumerate(values,13):
        _, cols = grid["terms"](m, 32, 999999, 10**6)
        assert cols[-1][-1] == c
        assert len(cols) == m and all(len(row) == 1+32*(m-1) for row in cols)
        k = 44*m
        x = F(k*m, k+m)
        linear = F(11750*m, 100000*(k+m))
        coefficient = F(15015, 100000) - x*(
            F(15, 1000*k*k) + F(1, 10*k*m) + F(103, 1000*m*m))
        diff = F(c, 10**12)-linear
        assert coefficient > 0 and diff > 0 and diff**2 < x*coefficient**2
        print("Rejections, first capacity and root in trillionths", m, k, c)


def remainder():
    """Count the residual strict comparisons, first by m and then by k."""
    def inside(k, m):
        return (13 <= m < 125000 and 5 <= k < 44*m and k*m < 2500*(k+m)
                and (k < 8*m or (m < 57 and k < 8*m+640)))

    pairs = nmax = kmax = 0
    for m in range(13, 125000):
        a = min(44*m-1, 8*m-1+(640 if m < 57 else 0))
        k = min(a, (2500*m-1)//(m-2500)) if m > 2500 else a
        assert inside(5, m) and inside(k, m) and not inside(k+1, m)
        pairs += k-4
        kmax, nmax = max(kmax, k), max(nmax, k+m)
    assert (pairs, kmax, nmax) == (373891935, 22495, 127550)

    transpose = 0
    for k in range(5, 22496):
        ceiling = min(124999, (2500*k-1)//(k-2500)) if k > 2500 else 124999
        for a, b in ((max(13, k//44+1, (k-640)//8+1), 56),
                     (max(57, k//8+1), ceiling)):
            assert b <= ceiling
            if a <= b:
                assert inside(k, a) and inside(k, b)
                transpose += b-a+1
    assert transpose == pairs
    assert inside(22495, 2812) and inside(2551, 124999)
    print("Finite reduction for strict decrease. Pairs, largest k, largest N", pairs, kmax, nmax)


if __name__ == "__main__":
    pair()
    large()
    affine()
    remainder()
