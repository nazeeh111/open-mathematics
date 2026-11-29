"""Certify a quotient lower bound with a truncated algebra over F_2."""

import argparse
from collections import defaultdict
from itertools import product


def put(basis, vector):
    while vector:
        pivot = vector.bit_length() - 1
        if pivot not in basis:
            basis[pivot] = vector
            return
        vector ^= basis[pivot]


def bits(vector):
    while vector:
        low = vector & -vector
        yield low.bit_length() - 1
        vector ^= low


parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--pairs", action="store_true",
                    help="impose fourth powers only as needed for products of involutions")
parser.add_argument("--degree", type=int, choices=(5, 6, 7), default=5)
args = parser.parse_args()
pair_mode = args.pairs
MAX_DEGREE = args.degree

words = {d: [w for w in product(range(4), repeat=d)
             if all(a != b for a, b in zip(w, w[1:]))]
         for d in range(1, MAX_DEGREE + 1)}
index = {d: {w: i for i, w in enumerate(ws)} for d, ws in words.items()}


def multiply(a, m, b, n):
    result = 0
    for i in bits(a):
        for j in bits(b):
            word = words[m][i] + words[n][j]
            k = index[m + n].get(word)
            if k is not None:
                result ^= 1 << k
    return result



# Collect the coefficient of each squarefree Boolean monomial in u^4.
# The coefficient of a support S sums the words obtained from all ordered
# quadruples of basis monomials that use exactly the members of S.
monomials = [w for d in range(1, MAX_DEGREE - 2) for w in words[d]]
coefficients = defaultdict(int)


def collect(word, support, remaining):
    if not remaining:
        coefficients[len(word), frozenset(support)] ^= 1 << index[len(word)][word]
        return
    max_length = MAX_DEGREE - len(word) - remaining + 1
    for i, w in enumerate(monomials):
        if len(w) > max_length:
            break
        if not word or word[-1] != w[0]:
            collect(word + w, support + (i,), remaining - 1)


if not pair_mode:
    collect((), (), 4)
relations = {d: {} for d in words}
for (degree, _), vector in coefficients.items():
    put(relations[degree], vector)


def involution_quadratics(i):
    if i is None:
        return [1 << j for j in range(len(words[2]))]
    return [(1 << index[2][i, j]) ^ (1 << index[2][j, i])
            for j in range(4) if j != i]


def bounded_subsets(directions, budget, start=0):
    yield ()
    for i in range(start, len(directions)):
        direction = directions[i]
        weight = direction[0] - 1
        if weight > budget:
            break
        for rest in bounded_subsets(directions, budget - weight, i + 1):
            yield (direction,) + rest


def fourth_component(parts, degree):
    square = [0] * (degree - 1)
    for n in range(2, degree - 1):
        for m in range(1, n):
            square[n] ^= multiply(parts[m], m, parts[n - m], n - m)
    result = 0
    for n in range(2, degree - 1):
        result ^= multiply(square[n], n, square[degree - n], degree - n)
    return result


if pair_mode:
    for i, j in product([None, 0, 1, 2, 3], repeat=2):
        x = 0 if i is None else 1 << i
        y = 0 if j is None else 1 << j
        linear = x ^ y
        if not linear:
            # An element starting in degree two has fourth power in degree eight.
            continue
        base = multiply(x, 1, y, 1)
        basis = involution_quadratics(i) + involution_quadratics(j)
        square = multiply(linear, 1, linear, 1)
        put(relations[4], multiply(square, 2, square, 2))

        for d in range(5, MAX_DEGREE + 1):
            directions = [(2, v) for v in basis]
            directions += [(n, 1 << k) for n in range(3, d - 2)
                           for k in range(len(words[n]))]
            # Evaluations on these supports span all coefficients of weight <= d-4.
            for subset in bounded_subsets(directions, d - 4):
                parts = [0, linear, base] + [0] * (d - 5)
                for n, v in subset:
                    parts[n] ^= v
                put(relations[d], fourth_component(parts, d))

# Generate the homogeneous ideal by closing under left and right multiplication
# by the four letters, in ascending degree.
for d in range(4, MAX_DEGREE):
    for a in relations[d].values():
        for b in (1, 2, 4, 8):
            put(relations[d + 1], multiply(a, d, b, 1))
            put(relations[d + 1], multiply(b, 1, a, d))

grades = {1: {i: 1 << i for i in range(4)}}
for d in range(2, MAX_DEGREE + 1):
    basis = dict(relations[d])
    for m in range(1, d // 2 + 1):
        n = d - m
        for a in grades[m].values():
            if m == n:
                put(basis, multiply(a, m, a, m))
            for b in grades[n].values():
                put(basis, multiply(a, m, b, n) ^ multiply(b, n, a, m))
    grades[d] = {p: v for p, v in basis.items() if p not in relations[d]}

dimensions = [len(grade) for grade in grades.values()]
print("Fourth-power ideal dimensions:", [len(grade) for grade in relations.values()])
print("Certified filtration lower bounds:", dimensions)
print("Lower-bound exponent:", sum(dimensions))


def reduce_degree(vector, degree):
    for pivot, relation in sorted(relations[degree].items(), reverse=True):
        if vector & (1 << pivot):
            vector ^= relation
    return vector


def unit_product(a, b):
    # Tuples store the positive-degree part of a unit, with degree zero omitted.
    result = [x ^ y for x, y in zip(a, b)]
    for d in range(2, MAX_DEGREE + 1):
        for m in range(1, d):
            n = d - m
            result[d - 1] ^= multiply(a[m - 1], m, b[n - 1], n)
    return tuple(reduce_degree(v, d) for d, v in enumerate(result, 1))


def unit_inverse(a):
    square = unit_product(a, a)
    fourth = unit_product(square, square)
    return unit_product(unit_product(fourth, square), a)


def group_order_exponent(number_of_letters):
    generators = {}

    def add(element):
        for d, vector in enumerate(element):
            if vector:
                pivot = d, -(vector.bit_length() - 1)
                if pivot not in generators:
                    generators[pivot] = element, unit_inverse(element)
                    return True
                element = unit_product(generators[pivot][1], element)
                return add(element)
        return False

    for i in range(number_of_letters):
        add((1 << i,) + (0,) * (MAX_DEGREE - 1))

    while True:
        initial_size = len(generators)
        ordered = [pair for _, pair in sorted(generators.items())]
        for j, (b, inverse_b) in enumerate(ordered):
            add(unit_product(b, b))
            for a, inverse_a in ordered[:j]:
                add(unit_product(unit_product(inverse_a, inverse_b), unit_product(a, b)))
        if initial_size == len(generators):
            return initial_size


for number_of_letters in ((2, 3, 4) if MAX_DEGREE <= 6 else (2, 3)):
    exponent = group_order_exponent(number_of_letters)
    print(f"Exact order for {number_of_letters} generators in this quotient: 2^{exponent}")
