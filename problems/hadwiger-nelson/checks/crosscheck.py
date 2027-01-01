"""Independent rational isolation of the critical two-circle parameter.

Only the bracket is read, and neither trigonometry nor the other verifier
is used. See small.md for the reduction to the polynomial.
"""
from fractions import Fraction as Q
from pathlib import Path
import json


def sign_test(x):
    # P(x) = 3*x**8 - 15*x**6 + 33*x**4 - 21*x**2 + 4.
    z = x*x
    return (((3*z-15)*z+33)*z-21)*z+4


def verify(lo, hi):
    if not Q(3,5) <= lo < hi <= Q(2,3):
        raise ValueError("root isolation range")
    if not sign_test(lo)>0 or not sign_test(hi)<0:
        raise ValueError("endpoint signs")
    return True


if __name__=="__main__":
    data = json.loads(Path(__file__).with_name('sectors.json').read_text())
    a,b = map(Q, data['root'])
    verify(a,b)
    c = Q("0.63011921964695508146907417479015630063")
    verify(c,c+Q(1,10**38))
    for pair in [(a, Q("0.630119219646955081")), (c+Q(1,10**38), b), (b,a)]:
        try:
            verify(*pair)
        except ValueError:
            continue
        raise ArithmeticError("accepted false bracket")
    print("OK: both signs, 38-place enclosure, three negative tests")
