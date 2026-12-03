"""Generate the nine-parameter ququart inputs using only Gaussian-rational arithmetic.

Pass x y z tau1 tau2 tau3 m21 m31 m32 (integers or fractions). With no
arguments, check a sample and print its normalized encoding matrices.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent / "feedback-chart"))
from instance import ONE, ZERO, add, adjoint, matrix_product, mul, scale

I = ((ONE, ZERO), (ZERO, ONE))
X = ((ZERO, ONE), (ONE, ZERO))
Y = ((ZERO, (Q(0), Q(-1))), ((Q(0), Q(1)), ZERO))
Z = ((ONE, ZERO), (ZERO, (Q(-1), Q(0))))
PAULI = (X, Y, Z)


def kron(a, b):
    return tuple(tuple(mul(c, e) for c in row for e in other)
                 for row in a for other in b)


def bloch(coefficients):
    return tuple(tuple(tuple(sum(coefficients[k]*PAULI[k][i][j][h] for k in range(3))
                             for h in range(2)) for j in range(2)) for i in range(2))


def encodings(parameters):
    x, y, z, t1, t2, t3, m21, m31, m32 = map(Q, parameters)
    if min(x, y, z, t1, t2, t3) <= 0:
        raise ValueError("x, y, z and the three tau parameters must be positive")
    axes = ((0, -y, x), (z, 0, -1/x), (-1/z, 1/y, 0))
    prefixes = ((), (m21,), (m31, m32))
    eye = kron(I, I)
    result = []
    for i, (v, prefix, tau) in enumerate(zip(axes, prefixes, (t1, t2, t3))):
        c = 1 + sum(a*a for a in v + prefix)
        diagonal = (c-tau*tau)/(2*tau)
        norm = (c+tau*tau)/(2*tau)
        tag = prefix + (diagonal,) + (0,)*(2-i)
        local, interaction = kron(bloch(v), I), kron(PAULI[i], bloch(tag))
        gate = tuple(tuple(scale(1/norm, add(eye[j][k], mul((0, 1),
                     add(local[j][k], interaction[j][k]))))
                     for k in range(4)) for j in range(4))
        assert matrix_product(adjoint(gate), gate) == eye
        for previous in result:
            relative = matrix_product(adjoint(previous), gate)
            assert all(sum(relative[j][j][h] for j in range(4)) == 0 for h in range(2))
        result.append(gate)
    return tuple(result)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("verification requires assertions")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("parameters", nargs="*", type=Q)
    args = parser.parse_args()
    if args.parameters and len(args.parameters) != 9:
        parser.error("expected nine rational parameters")
    gates = encodings(args.parameters or (2, 3, 4, 1, 2, 3, -1, 2, -3))
    print(json.dumps(gates, default=str))
