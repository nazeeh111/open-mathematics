"""Certify the alternating-word algebra quotient lower bound for Kourovka 20.50."""

import argparse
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
parser.add_argument("--degree", type=int, choices=(6, 7), default=7)
MAX_DEGREE = parser.parse_args().degree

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



relations = {d: {} for d in words}


def bounded_subsets(directions, budget, start=0):
    yield ()
    for i in range(start, len(directions)):
        direction = directions[i]
        weight = direction[0] - 1
        if weight > budget:
            break
        for rest in bounded_subsets(directions, budget - weight, i + 1):
            yield (direction,) + rest


def kernel_of_cubic_bracket(linear):
    pivots = {}
    kernel = []
    for i in range(len(words[3])):
        cubic = 1 << i
        image = multiply(linear, 1, cubic, 3) ^ multiply(cubic, 3, linear, 1)
        for pivot, rel in sorted(relations[4].items(), reverse=True):
            if image & (1 << pivot):
                image ^= rel
        while image:
            pivot = image.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = image, cubic
                break
            previous, preimage = pivots[pivot]
            image ^= previous
            cubic ^= preimage
        else:
            kernel.append(cubic)
    return kernel


def choices(i, side, d):
    if i is None:
        return [(n, side, 1 << k) for n in range(2, d - 2)
                for k in range(len(words[n]))]
    v = [(2, side, 1 << j) for j in range(4) if j != i]
    if d >= 6:
        v += [(3, side, k) for k in kernel_of_cubic_bracket(1 << i)]
    if d >= 7:
        v += [(4, side, 1 << k) for k in range(len(words[4]))]
    return v


def alternating_component(a, b, d):
    products = [[0] * (d - 1) for _ in range(2)]
    for n in range(2, d - 1):
        for m in range(1, n):
            products[0][n] ^= multiply(a[m], m, b[n - m], n - m)
            products[1][n] ^= multiply(b[m], m, a[n - m], n - m)
    result = 0
    for prod in products:
        for n in range(2, d - 1):
            result ^= multiply(prod[n], n, prod[d - n], d - n)
    return result


linear_options = [None, 0, 1, 2, 3]
for i, j in product(range(4), repeat=2):
    put(relations[4], alternating_component([0, 1 << i], [0, 1 << j], 4))

for i, j in product(linear_options, repeat=2):
    x = 0 if i is None else 1 << i
    y = 0 if j is None else 1 << j
    if not (x or y):
        continue
    for d in range(5, MAX_DEGREE + 1):
        directions = sorted(choices(i, 0, d) + choices(j, 1, d))
        for subset in bounded_subsets(directions, d - 4):
            a = [0, x, 0, 0, 0]
            b = [0, y, 0, 0, 0]
            for n, side, v in subset:
                (a, b)[side][n] ^= v
            for parts in (a, b):
                if parts[1]:
                    v = parts[2]
                    parts[2] = (multiply(parts[1], 1, v, 1)
                                ^ multiply(v, 1, parts[1], 1))
                    parts[3] ^= multiply(v, 1, parts[2], 2)
            put(relations[d], alternating_component(a, b, d))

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
print("Alternating relation ideal dimensions:", [len(grade) for grade in relations.values()])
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


for number_of_letters in (2, 3):
    exponent = group_order_exponent(number_of_letters)
    print(f"Exact order for {number_of_letters} generators in this quotient: 2^{exponent}")
