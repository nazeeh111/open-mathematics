"""Exact product-atom certificate for the tilted tags in tagged-ppt.md."""
from fractions import Fraction as Q


# Entries encode x + y*i*sqrt(3). Seed components are in units of 1/10000.
ZERO = (Q(0), Q(0))
ONE = (Q(1), Q(0))
OMEGA = (Q(-1, 2), Q(1, 2))
AMPLITUDE = Q(7, 9)
SEEDS = (
    (((-4963, 4540), (2552, 1530)), (0, 1), ((3962, 2285), (-3426, -2097))),
    (((-2187, 4180), (-1770, 3636)), (0, 3), ((5298, -1167), (4054, -561))),
    (((4635, 2257), (7688, 1172)), (0, 3), ((2238, 2289), (2508, 1825))),
    (((5236, 3543), (4689, 2077)), (0, 3), ((-1317, 3645), (-1774, 917))),
    (((-1503, 908), (4829, 4897)), (0, 1), ((1575, -3933), (2205, -1962))),
    (((-4810, -2947), (4934, -2970)), (0, 1), ((-3894, -2355), (4184, -2063))),
)


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def scale(a, c):
    return a[0] * c, a[1] * c


def mul(a, b):
    return a[0] * b[0] - 3 * a[1] * b[1], a[0] * b[1] + a[1] * b[0]


def conj(a):
    return a[0], -a[1]


def divide(a, b):
    denominator, imaginary = mul(b, conj(b))
    assert denominator > 0 and imaginary == 0
    return scale(mul(a, conj(b)), 1 / denominator)


def dot(a, b):
    result = ZERO
    for x, y in zip(a, b, strict=True):
        result = add(result, mul(x, y))
    return result


def decode(pair):
    return Q(pair[0], 10000), Q(pair[1], 10000)


def pauli_images(a):
    x, y = a
    # X, iY, Z, I differ from conventional Pauli representatives only by phase.
    return (y, x), (y, scale(x, -1)), (x, scale(y, -1)), a


def solve_bob(u, pivots, free_values, tags):
    images = pauli_images(u)
    equations = [[mul(conj(tag_coordinate), payload_coordinate)
                  for tag_coordinate in tags[i] for payload_coordinate in images[i]]
                 for i in (1, 2)]
    free = [i for i in range(4) if i not in pivots]
    out = [ZERO] * 4
    for i, value in zip(free, free_values, strict=True):
        out[i] = decode(value)
    rhs = [scale(dot([row[i] for i in free], [out[i] for i in free]), -1)
           for row in equations]
    k, l = pivots
    a, b = equations[0][k], equations[0][l]
    c, d = equations[1][k], equations[1][l]
    determinant = add(mul(a, d), scale(mul(b, c), -1))
    out[k] = divide(add(mul(d, rhs[0]), scale(mul(b, rhs[1]), -1)), determinant)
    out[l] = divide(add(mul(a, rhs[1]), scale(mul(c, rhs[0]), -1)), determinant)
    assert all(dot(row, out) == ZERO for row in equations)
    assert out != [ZERO] * 4
    return out[:2], out[2:]


def projection_coordinates(x, y):
    # The Bell contraction includes 1/sqrt(2), giving 1/2 in each entry.
    a, b = scale(mul(x, conj(x)), Q(1, 2)), scale(mul(y, conj(y)), Q(1, 2))
    z = scale(mul(x, conj(y)), Q(1, 2))
    assert a[1] == b[1] == 0
    return a[0], b[0], *z


def rotated(block, power, omega_powers):
    a, b, x, y = block
    # Conjugating by diag(1, omega**power) multiplies the upper entry by omega**(-power).
    return a, b, *mul((x, y), omega_powers[-power % 3])


def column(seed, omega_powers, tags):
    raw_u, pivots, free = seed
    u = tuple(map(decode, raw_u))
    bob = solve_bob(u, pivots, free, tags)
    blocks = [projection_coordinates(*(dot(row, image) for row in bob))
              for image in pauli_images(u)]
    occupied = [sum(entries) for entries in zip(blocks[0],
                rotated(blocks[2], 1, omega_powers), rotated(blocks[1], 2, omega_powers))]
    return occupied + [3 * blocks[3][0], 3 * blocks[3][1]]


def weights(columns, target):
    rows = [list(row) + [t] for row, t in zip(zip(*columns), target, strict=True)]
    for i in range(len(rows)):
        index = next(j for j in range(i, len(rows)) if rows[j][i])
        rows[i], rows[index] = rows[index], rows[i]
        pivot = rows[i][i]
        rows[i] = [x / pivot for x in rows[i]]
        for j, row in enumerate(rows):
            if i != j:
                rows[j] = [x - row[i] * y for x, y in zip(row, rows[i], strict=True)]
    return [row[-1] for row in rows]


def main():
    if not __debug__:
        raise RuntimeError("certificate verification requires assertions")

    omega_powers = (ONE, OMEGA, mul(OMEGA, OMEGA))
    assert mul(omega_powers[1], omega_powers[2]) == ONE
    assert add(add(*omega_powers[:2]), omega_powers[2]) == ZERO
    tags = [(ONE, scale(phase, AMPLITUDE)) for phase in omega_powers]
    tilt = (1 - AMPLITUDE**2) / (1 + AMPLITUDE**2)
    assert tilt == Q(16, 65)
    assert 0 < 3 * tilt < 1
    assert all(tags[i] != tags[j] for i in range(3) for j in range(i))

    columns = [column(seed, omega_powers, tags) for seed in SEEDS]
    target = (Q(1), Q(1), Q(0), Q(0), Q(1), Q(1))
    solution = weights(columns, target)
    assert min(solution) > Q(1, 20)
    assert [sum(w * entry for w, entry in zip(solution, row, strict=True))
            for row in zip(*columns)] == list(target)
    print("Verified six positive product-atom orbit weights and complete perfect SEP effects.")


if __name__ == "__main__":
    main()
