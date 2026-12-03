"""Exact exterior-square one-way discriminator for the balanced SU(4) encodings."""
from collections import Counter
from itertools import product
from fractions import Fraction as Q
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE / "feedback-chart/pencil"))
from balanced_inputs import encodings
from check_endpoint import exterior, hodge_basis
from instance import adjoint, matrix_product
from check_imprimitive_graph import multiply, subtract, transpose


def rotation(gate):
    basis = hodge_basis()
    entries = matrix_product(adjoint(basis), matrix_product(exterior(gate), basis))
    assert all(im == 0 for row in entries for _, im in row)
    return [[re / 2 for re, _ in row] for row in entries]


def discriminator(gates):
    r, s = [rotation(matrix_product(adjoint(gates[0]), u)) for u in gates[1:]]
    h = multiply(transpose(r), s)
    a, b, c = (subtract(m, transpose(m)) for m in (r, s, h))
    m = multiply(multiply(a, b), c)
    trace = sum(m[i][i] for i in range(6))
    trace_square = sum(m[i][j]*m[j][i] for i in range(6) for j in range(6))
    return 2*trace_square - trace**2


def trace_class(word):
    letters = []
    for letter in word:
        if letters and letters[-1] == letter.swapcase():
            letters.pop()
        else:
            letters.append(letter)
    while len(letters) > 1 and letters[0] == letters[-1].swapcase():
        letters = letters[1:-1]
    word = "".join(letters)
    inverse = word[::-1].swapcase()
    return min((w[i:] + w[:i] for w in (word, inverse) for i in range(len(w))),
               default="identity")


def check_trace_identity():
    counts = Counter()
    for i, j, k in product(range(2), repeat=3):
        prefix = "rR"[i] + "sS"[j]
        for suffix in (("Rs", "Sr")[k], ("sR", "rS")[k]):
            counts[trace_class(prefix + suffix)] += (-1)**(i+j+k)
    assert all(count == 0 for count in counts.values())


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("verification requires assertions")
    check_trace_identity()
    for parameter, sign in ((-1, 1), (Q(-3, 2), -1)):
        gates = encodings((2, 3, 4, 1, 2, 3, parameter, 2, -3))
        delta = discriminator(gates)
        assert sign*delta > 0 and delta == discriminator([transpose(u) for u in gates])
        print(f"m21 = {parameter}, exact discriminator = {delta}")
