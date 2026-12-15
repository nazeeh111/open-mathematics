"""Exact construction of the symmetric function on a probability interval."""
from fractions import Fraction
from math import isqrt
import sys

L = 10**12
W = 400


def require(ok, name):
    if not ok:
        raise ArithmeticError(name)


def coefficients():
    # loss and speed are in units of 1/(LW^2) and 1/(LW).
    value = 2*L*W**2//5
    speed = previous = 0
    for i in range(W):
        # 8 c (value - speed - c) >= L^2 W^2
        b = value-speed
        disc = b*b-L*L*W*W//2
        require(disc >= 0, 'discriminant')
        c = (b-isqrt(disc)+1)//2
        require(previous <= c, 'increasing curvature')
        yield c-previous
        value -= speed+c
        speed += 2*c
        previous = c


def verify(terms):
    require(len(terms) == W and min(terms) >= 0, 'weights')
    require(sum((W-i)*x for i, x in enumerate(terms)) <= L*W, 'Lipschitz constant')
    mass = 0
    least = None
    for i, x in enumerate(terms):
        mass += x
        loss = sum(r*(i+1-j)**2 for j, r in enumerate(terms[:i+1]))
        gap = 8*mass*(2*L*W**2//5-loss)-L**2*W**2
        require(gap >= 0, 'local curvature')
        least = gap if least is None else min(least, gap)
    require(5*loss < 2*L*W**2, 'terminal value')
    return Fraction(2, 5)-Fraction(loss, L*W**2), least


def lean(terms):
    print('import Prophet58.BulkScan\n')
    print('namespace Prophet58.Bulk\n')
    print('set_option maxRecDepth 32768')
    print('set_option maxHeartbeats 4000000\n')
    print('def data : List Weight := [')
    print(',\n'.join(f'  ⟨{i}, {w}⟩' for i, w in enumerate(terms))+']\n')
    print('theorem passed : check data = true := scanned data (by decide +kernel)\n')
    print('end Prophet58.Bulk')


if __name__ == '__main__':
    samples = list(coefficients())
    end, slack = verify(samples)
    if sys.argv[1:] == ['lean']:
        lean(samples)
    elif len(sys.argv) == 1:
        print('Intervals', W)
        print('Endpoint', end)
        print('Minimum integral slack', slack)
    else:
        raise SystemExit('Use no argument or lean')
