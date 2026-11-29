"""Compute a nonzero third Engel commutator in the admissible class-seven model."""

from prefix_bound import multiply, refined


def bracket(x, i, y, j):
    return multiply(x, i, y, j) ^ multiply(y, j, x, i)


a, b, c, d = (1, 2, 4, 8)
root = bracket(b ^ c, 1, a, 1)
value = d
degree = 1
for _ in range(3):
    value = bracket(value, degree, root, 2)
    degree += 2
for pivot, relation in sorted(refined.items(), reverse=True):
    if value & (1 << pivot):
        value ^= relation
assert value != 0
print("Degree-seven Engel remainder, number of nonzero coordinates:", value.bit_count())
