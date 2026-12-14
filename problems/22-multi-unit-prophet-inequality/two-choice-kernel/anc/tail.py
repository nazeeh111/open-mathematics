"""Rational replay of the proof for N >= 256 (standard library)."""
from fractions import Fraction as Q
from math import factorial
from pathlib import Path
from runpy import run_path


def check(ok, message):
    if not ok:
        raise ArithmeticError(message)


def exp_lower(x):
    return sum(x**i / factorial(i) for i in range(17))


def analytic():
    # The estimates below use rational inequalities and positive arguments.
    for x, y in [('2.24', Q(10000, 1065)), ('.414', Q('1.512')),
                 ('1.61', Q(5)), ('2.3', Q(10000, 1003)), ('1', Q(2))]:
        check(exp_lower(Q(x)) > y, 'exponential comparison')
    x = Q(1, 254)
    check(Q(9, 4) - Q(81, 32)*x >= Q('2.24'), 'second discount')
    # Check the positive and negative powers at both endpoints after
    # the univariate estimates from the proof.
    for v in [Q(0), x]:
        check(2-4*v >= Q('1.98'), 'main logarithm')
        P = (2*v+Q(1, 5))**2 + 2*(2*v+Q(1, 5)) + Q(64, 81)*(Q('.1065')+Q(5, 4))
        check(P <= Q('1.512')+Q('4.816')*v, 'moment polynomial')
        check(P <= Q('1.512')*(1+Q('3.2')*v), 'moment logarithm')
        H = Q('.46')
        deficit = 2+Q('1.98')*v-Q('.414')-Q('3.2')*v
        upper = H + Q('.319')*(Q('2.125')+Q('2.1')*v+Q('1.61')-H/2)
        check(deficit > upper, 'strict tilt test')
    # The upper Taylor sum for s has the polynomial (1+2x)
    # times (A - Bx + Cx^2) divided by 2.
    a, b = Q(2), Q(9, 4)
    A, B, C = a+b, (a*a+b*b)/2, (a**3+b**3)/3
    check(A/2 == Q('2.125') and 2*A-B <= Q('4.2') and C-2*B+2*C*x < 0,
          'price comparison')
    check(Q(1, 2)-Q(1, 24)+(Q(1, 8)+x**3)/120 < H, 'entropy ceiling')
    check(Q('.841')*Q('.1')*Q('10.6')*Q('.1003') <= Q('.0895'), 'fee')
    check(Q('.965')**255 * (2+Q('.035')*254) < Q('.0013'), 'forced length')
    check(Q('.841')*Q('.0013') < Q('.0011'), 'forced rebate')
    surplus = Q('.319') - Q('.23')*(Q('.319')+Q('.0011'))/Q('.965')
    surplus -= (Q('.47')**2+Q('.3635')+Q('.0895')) / Q('2.8')
    check(surplus > Q(1, 500), 'strict surplus')
    print('Lower bound for the surplus', surplus)


def potentials(rows):
    # Independently interpret integer slopes as exact rationals.
    D = 1024
    A = B = Q(0)
    count = 0
    for i, z1, z2, a, b in rows:
        check(i == count and 0 <= a <= b, 'grid order')
        for z, shift, delta, credit in [(z1, 6, a, A), (z2, 4, b, B-A)]:
            t, v = Q(max(0, i-shift), D), Q(z, 10**6)
            check(0 <= v < 256, 'discount range')
            check(t <= ((256-v)/(256+v))**128, 'logarithmic certificate')
            jump = 1 - t*(1+v)
            check(0 <= jump <= 1, 'profile domain')
            q = max(Q(0), jump**2-credit)
            payment = Q(23, 10)*q + Q(5, 2)*q*q
            check(payment <= D*Q(delta, (D*10**6)**2), 'slope')
        A += Q(a, (D*10**6)**2)
        B += Q(b, (D*10**6)**2)
        count += 1
    check(count == 321 and b == 0, 'flat continuation')
    check(0 <= A <= B <= Q('.3635'), 'terminal ceiling')
    print('Grid rows', count, 'including the constant continuation')
    print('Final A', A)
    print('Final B', B)


if __name__ == '__main__':
    analytic()
    module = run_path(str(Path(__file__).with_name('curves.py')))
    potentials(module['steps']())
    print('All checks passed')
