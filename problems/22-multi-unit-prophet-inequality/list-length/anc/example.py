"""Exact list-length comparison, by the Bellman recursion and grid coverage."""
from fractions import Fraction as F
from itertools import product


def certificate(values, v, p, q):
    length = len(values)
    # Denominators for n independent draws divide length**n.
    layer = [F(0)] * 3
    for _ in range(3):
        layer = [F(0)] + [
            sum(max(x + layer[j-1], layer[j]) for x in values) / length
            for j in range(1, 3)
        ]
    top = F(sum(sum(sorted(trial)[1:]) for trial in product(values, repeat=3)), length**3)
    if layer[2] != v*top:
        raise ArithmeticError("upper")
    result = []
    for i in range(length+1):
        x = F(i, length)
        c = min(p,x) + p*(min(q,x)+(1-q)*x) + 2*(1-p)*x
        slack = c - v*(3*x-x**3)
        if min(p, q, 1-p, 1-q, slack) < 0:
            raise ArithmeticError("lower")
        result.append(slack)
    print(length, layer[2], top, v)
    print(*(str(s) for s in result))
    return v


if __name__ == "__main__":
    nine = certificate([12]+3*[3]+3*[2]+2*[0], F(1809,1934), F(1229,1934), F(1192,3687))
    ten = certificate([27]+4*[7]+3*[5]+2*[0], F(1700,1817), F(1144,1817), F(46,143))
    if nine >= ten:
        raise ArithmeticError("list length")
    print("Increase", ten-nine)
