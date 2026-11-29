"""Certify the degree-seven lower bound using generated-subgroup prefixes."""

from itertools import product

from alternating_bound import (
    MAX_DEGREE, alternating_component, bounded_subsets, grades,
    linear_options, multiply, put, reduce_degree, relations, words,
)


if MAX_DEGREE != 7:
    raise SystemExit("The prefix calculation requires the degree-seven model.")

IDENTITY = (0, 0, 0, 0)


def linear_unit(i):
    return IDENTITY if i is None else (1 << i, 0, 0, 0)


def prefix_product(a, b):
    result = [x ^ y for x, y in zip(a, b)]
    for d in range(2, 5):
        for m in range(1, d):
            n = d - m
            result[d - 1] ^= multiply(a[m - 1], m, b[n - 1], n)
    return tuple(reduce_degree(v, d) for d, v in enumerate(result, 1))


def prefix_inverse(a):
    square = prefix_product(a, a)
    fourth = prefix_product(square, square)
    return prefix_product(prefix_product(fourth, square), a)


def prefix_basis():
    stored = {}

    def insert(unit):
        for d, vector in enumerate(unit, 1):
            if vector:
                pivot = d, 1 - vector.bit_length()
                if pivot in stored:
                    return insert(prefix_product(stored[pivot][1], unit))
                stored[pivot] = unit, prefix_inverse(unit)
                return

    for i in range(4):
        insert(linear_unit(i))

    while True:
        ordered = [pair for _, pair in sorted(stored.items())]
        for j, (b, inverse_b) in enumerate(ordered):
            insert(prefix_product(b, b))
            for a, inverse_a in ordered[:j]:
                insert(prefix_product(prefix_product(inverse_a, inverse_b), prefix_product(a, b)))
        if len(ordered) == len(stored):
            break

    result = {d: [] for d in range(1, 5)}
    for (degree, _), (unit, _) in sorted(stored.items()):
        result[degree].append(unit)
    return result


def square_constraints(x, unit):
    cubic = unit[2]
    quartic = unit[3] ^ multiply(x, 1, cubic, 3)
    degree4 = reduce_degree(multiply(x, 1, cubic, 3) ^ multiply(cubic, 3, x, 1), 4)
    degree5 = reduce_degree(multiply(x, 1, quartic, 4) ^ multiply(quartic, 4, x, 1), 5)
    return (degree4 << len(words[5])) | degree5


def side_directions(i, side, basis):
    if i is None:
        return [(d, side, unit) for d in (2, 3) for unit in basis[d]]

    pivots = {}
    allowed = [(2, side, linear_unit(j)) for j in range(4) if j != i]
    # Insert quartics first so cubic kernel vectors may use quartic corrections,
    # while the quartic kernel vectors remain supported entirely in degree four.
    for d in (4, 3):
        for unit in basis[d]:
            image = square_constraints(1 << i, unit)
            while image:
                pivot = image.bit_length() - 1
                if pivot not in pivots:
                    pivots[pivot] = image, unit
                    break
                previous, preimage = pivots[pivot]
                image ^= previous
                unit = tuple(a ^ b for a, b in zip(unit, preimage))
            else:
                allowed.append((d, side, unit))
    return allowed


def prefix(i, side, subset):
    unit = linear_unit(i)
    conjugator = IDENTITY
    for d, which_side, direction in subset:
        if side != which_side:
            continue
        if i is not None and d == 2:
            conjugator = prefix_product(conjugator, direction)
        else:
            unit = prefix_product(unit, direction)
    return (0,) + prefix_product(prefix_product(prefix_inverse(conjugator), unit), conjugator)


basis = prefix_basis()
print("Generated subgroup prefix dimensions:", [len(v) for v in basis.values()])

refined = {}
for relation in relations[6].values():
    for letter in (1, 2, 4, 8):
        put(refined, multiply(relation, 6, letter, 1))
        put(refined, multiply(letter, 1, relation, 6))
for i, j in product(linear_options, repeat=2):
    if i is None and j is None:
        continue
    directions = sorted(side_directions(i, 0, basis) + side_directions(j, 1, basis))
    for subset in bounded_subsets(directions, 3):
        a = prefix(i, 0, subset)
        b = prefix(j, 1, subset)
        put(refined, alternating_component(a, b, 7))

certificate = dict(refined)
for m in (1, 2, 3):
    n = 7 - m
    for a in grades[m].values():
        for b in grades[n].values():
            put(certificate, multiply(a, m, b, n) ^ multiply(b, n, a, m))
dimensions = [len(grades[d]) for d in range(1, 7)] + [len(certificate) - len(refined)]
print("Refined degree-seven ideal dimension:", len(refined))
print("Refined filtration lower bounds:", dimensions)
print("Refined lower-bound exponent:", sum(dimensions))
