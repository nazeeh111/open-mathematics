"""Exact checks of the corner count for circular walks and interval plans.

Q[s] bounds circular walks and plans with two fixed endpoints, counted
by their number of corners. H[s] bounds plans with one fixed endpoint
and matched exterior intervals. E allows a flat root with two slots.
Only H and E through s=4 are needed for a cuboid.
"""
from fractions import Fraction
from math import factorial


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def weight_checks():
    growth = Fraction(3, 2)
    # Frequency two gives Q[2] = 2. Compare first or second leaf positions.
    require(growth**8 > 20 and Fraction(13, 10)**6 > Fraction(21, 5),
            'leaf bins at two corners')
    require(Fraction(1, 2) - 3/(2*growth**6) > Fraction(1, 3),
            'leaf bins at three corners')
    for s in range(4, 9):
        loss = s/(2*growth**13) + Fraction(s-3, 4*(s-3)+2)
        require(loss <= Fraction(1, 4), 'circular count')
    # log(2) = 2 atanh(1/3), a sum of positive terms.
    low = Fraction(69, 100)
    high = Fraction(13, 4)
    require(2*(Fraction(1, 3)+Fraction(1, 81)) > low, 'log(2) lower bound')
    require(sum(high**j/factorial(j) for j in range(8)) > 24,
            'log(24) upper bound')
    loss = Fraction(302, 1000)
    for s in (3, 4):
        skipped = s/(2*growth**8-1) + Fraction(s-2, 4*(s-2)+1)
        require(skipped < loss, 'weighted count')
    require(2*(1+high) < 22*(low-loss), 'weighted coefficient')


def estimate():
    weight_checks()
    Q = [0, 1, 2, 3*6*2*2]
    H = [0, 1, 2+2+8*2*2+6*2]
    E = [0] + [Q[s]+2*H[s] for s in (1, 2)]
    for s in range(3, 9):
        if s >= 4:
            branches = sum(H[j]*Q[s-j] for j in range(2, s//2+1))
            Q.append(8*(13*Q[s-1]+4*(s-3)*branches))
        if s <= 4:
            branches = sum(H[j]*E[s-j] for j in range(2, s))
            H.append(Q[s]+2*H[s-1]+22*(8*E[s-1]+4*(s-2)*branches))
            E.append(Q[s]+2*H[s])
    require(Q[8] == 64985168510976 and Q[8] < 10**14, 'corner count')
    return Q, H, E


if __name__ == '__main__':
    q, h, e = estimate()
    print('corners circular fixed_end extended_root')
    for i in range(1, 9):
        print(i, q[i], h[i] if i <= 4 else '-', e[i] if i <= 4 else '-')
    print('Total', q[8])
