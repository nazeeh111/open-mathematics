"""Binary linear equations for Hom_SL2(4)(U, End(U)/scalar)."""
from itertools import product


def times_alpha(a):
    # alpha^2 = alpha+1
    return ((a << 1) ^ (7 if a & 2 else 0)) & 3


def action(g, v):
    x, y = v & 3, v >> 2
    if g == 0:
        return (x ^ y) | (y << 2)
    if g == 1:
        return y | (x << 2)
    return times_alpha(x) | (times_alpha(times_alpha(y)) << 2)


def apply_matrix(a, v):
    result = 0
    for j in range(4):
        if v >> j & 1:
            result ^= (a >> (4*j)) & 15
    return result


def reduce_scalar(a):
    return a ^ (0x8421 if a >> 15 else 0)


def defect(i, b, g, j):
    # A trial map sends basis input i to matrix unit b modulo scalars.
    v = 1 << j
    lhs = (1 << b) if action(g, v) >> i & 1 else 0
    rhs = 0
    if j == i:
        for k in range(4):
            inv = next(w for w in range(16) if action(g, w) == 1 << k)
            rhs |= action(g, apply_matrix(1 << b, inv)) << (4*k)
    return reduce_scalar(lhs ^ rhs)


pivots = {}
for i, b in product(range(4), range(15)):
    column = sum(defect(i, b, g, j) << (15*(4*g+j))
                 for g, j in product(range(3), range(4)))
    while column and column.bit_length() in pivots:
        column ^= pivots[column.bit_length()]
    if column:
        pivots[column.bit_length()] = column
assert len(pivots) == 60
print("60 unknowns; defect rank 60; Hom dimension 0")
