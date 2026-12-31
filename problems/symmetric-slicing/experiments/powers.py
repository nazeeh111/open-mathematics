"""Exact moments in the determinant experiment, using only Python integers and fractions."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import permutations
from math import factorial as fact, prod


def determinant_powers(d, stop):
    """Return all monomials of each requested power, with row-major exponent arrays."""
    terms = []
    for indices in permutations(range(d)):
        signature = (-1) ** sum(x > y for i, x in enumerate(indices) for y in indices[i+1:])
        terms.append((tuple(i*d+j for i, j in enumerate(indices)), signature))
    table = {(0,) * (d*d): 1}
    for k in range(1, stop+1):
        out = defaultdict(int)
        for exps, value in table.items():
            for positions, sign in terms:
                key = list(exps)
                for i in positions:
                    key[i] += 1
                out[tuple(key)] += sign * value
        table = {a:b for a,b in out.items() if b}
        yield k, table


def moment(d, k, table):
    """Independent columns uniform in [-1,1]^d or in the l1 unit ball."""
    cube = cross = Q(0)
    for exps, value in table.items():
        if any(a % 2 for a in exps):
            continue
        cube += Q(value, prod(a+1 for a in exps))
        cross += Q(value * prod(fact(a) for a in exps)) * Q(fact(d), fact(d+k))**d
    return cube, cross


def require(ok):
    if not ok:
        raise ArithmeticError("unexpected determinant ratio")


def iid_fourth(d, cumulant):
    """Fourth moment relative to standard Gaussian for iid standardized entries."""
    return sum(cumulant**j * Q((d-j+1)*(d-j+2), fact(j)*(d+1)*(d+2)) for j in range(d+1))


def check():
    for d in (1, 2, 3):
        for power, table in determinant_powers(d, 4):
            if power % 2:
                continue
            cube, cross = moment(d, power, table)
            ratio = cross * fact(d)**power / cube
            if power == 2:
                require(cube == Q(fact(d), 3**d))
                require(cross == fact(d) * Q(2, (d+1)*(d+2))**d)
            else:
                gaussian = fact(d) * fact(d+2) // 2
                require(cube * 3**(2*d) / gaussian == iid_fourth(d, Q(-6,5)))
            if d <= 2:
                require(ratio == 1)
            else:
                require(ratio == {2: Q(243,250), 4: Q(50301,50078)}[power])
            print(f"d={d} s={power} cube={cube} cross={cross} Z-ratio={ratio}")
    # A clipped three-dimensional box, used by witnesses.py. In each orthant
    # remove the simplex y_i = 1 - |x_i| ≥ 0, sum y_i < 1 of volume 1/6.
    # E y_i = 1/4 and E y_i² = 1/10 on that simplex.
    mass = 1-Q(1,6)
    second = Q(1,3)-Q(1,6)*(1-2*Q(1,4)+Q(1,10))
    tilted = (3*second)**3
    require(tilted == Q(343,1000) and tilted < mass**5)
    print(f"Clipped box d=3: tilted={tilted} independent={mass**5} witness={Q(1,3**3*fact(3))}")


if __name__ == "__main__":
    check()
