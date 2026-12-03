"""Bounded rational flip-graph search starting at baseline48.json."""
import argparse
from collections import defaultdict
from fractions import Fraction
from itertools import combinations
import json
from math import gcd, lcm
from pathlib import Path
import random


def normalize(vector):
    denominator = lcm(*(x.denominator for x in vector))
    integers = tuple(int(x * denominator) for x in vector)
    divisor = gcd(*integers)
    if not divisor:
        return 0, integers
    if next(x for x in integers if x) < 0:
        divisor = -divisor
    return Fraction(divisor, denominator), tuple(x // divisor for x in integers)


def linear(a, x, b, y):
    return normalize(tuple(a * i + b * j for i, j in zip(x, y)))


def group_shared(terms):
    groups = defaultdict(list)
    for index, (vectors, _) in enumerate(terms):
        for mode, factor in enumerate(vectors):
            groups[mode, factor].append(index)
    return {(mode, factor): indices for (mode, factor), indices in groups.items()
            if len(indices) > 1}


def in_span(x, y, z, p, q, determinant):
    a = z[p] * y[q] - z[q] * y[p]
    b = x[p] * z[q] - x[q] * z[p]
    if all(determinant * w == a * u + b * v for u, v, w in zip(x, y, z)):
        return Fraction(a, determinant), Fraction(b, determinant)


def pivots(x, y):
    p = next(i for i, value in enumerate(x) if value)
    q = next(i for i in range(len(x)) if x[p] * y[i] != x[i] * y[p])
    return p, q, x[p] * y[q] - x[q] * y[p]


def attachments(terms):
    for mode in range(3):
        factors = [vectors[mode] for vectors, _ in terms]
        for i, j in combinations(range(len(terms)), 2):
            x, y = factors[i], factors[j]
            if x == y:
                continue
            pivot = pivots(x, y)
            for k in range(j + 1, len(terms)):
                z = factors[k]
                if in_span(x, y, z, *pivot):
                    yield mode, i, j, k


def rank_mod(vectors, prime=101):
    basis = {}
    for vector in vectors:
        row = [value % prime for value in vector]
        for pivot, previous in basis.items():
            if row[pivot]:
                row = [(a - row[pivot] * b) % prime for a, b in zip(row, previous)]
        pivot = next((i for i, value in enumerate(row) if value), None)
        if pivot is not None:
            inverse = pow(row[pivot], -1, prime)
            basis[pivot] = [inverse * value % prime for value in row]
    return len(basis)


def verify_isolation(terms, lines):
    assert all(mode == 0 for mode, *_ in lines)
    assert sorted(index for _, *line in lines for index in line) == list(range(len(terms)))
    for _, *line in lines:
        for mode in range(3):
            columns = [vectors[mode] for vectors, _ in terms]
            basis = [columns[index] for index in line]
            expected_rank = 2 if mode == 0 else 3
            assert rank_mod(basis) == expected_rank
            for index, outside in enumerate(columns):
                if index not in line:
                    assert rank_mod(basis + [outside]) == expected_rank + 1


def replace_factor(vectors, mode, vector):
    return vectors[:mode] + (vector,) + vectors[mode + 1:]


def split(terms, mode, i, j, k):
    vectors, scale = terms[k]
    x, y, z = [terms[index][0][mode] for index in (i, j, k)]
    a, b = in_span(x, y, z, *pivots(x, y))
    return (terms[:k] + terms[k + 1:]
            + [(replace_factor(vectors, mode, x), a * scale),
               (replace_factor(vectors, mode, y), b * scale)])


def join(terms, mode, active, outside, shear):
    vectors, scale = terms[active]
    other = terms[outside][0][mode]
    gain, residual = linear(1, vectors[mode], -shear, other)
    assert gain
    extended = terms.copy()
    extended[active] = replace_factor(vectors, mode, residual), scale * gain
    extended.append((replace_factor(vectors, mode, other), scale * shear))
    return move(extended, mode, outside, len(extended) - 1, shear)


def move(terms, mode, i, j, shear):
    x, sx = terms[i]
    y, sy = terms[j]
    p, q = (mode + 1) % 3, (mode + 2) % 3
    if x[p] == y[p] or x[q] == y[q]:
        if x[q] == y[q]:
            p, q = q, p
        scale, vector = linear(sx, x[q], sy, y[q])
        merged = [(replace_factor(x, q, vector), scale)] if scale else []
        return [term for k, term in enumerate(terms) if k not in (i, j)] + merged

    scale_x, new_x = linear(sx, x[q], shear, y[q])
    scale_y, new_y = linear(sy, y[p], -shear, x[p])
    next_terms = terms.copy()
    next_terms[i] = replace_factor(x, q, new_x), scale_x
    next_terms[j] = replace_factor(y, p, new_y), scale_y
    return next_terms


def load(path):
    terms = []
    for term in json.loads(path.read_text()):
        scale = Fraction(1)
        vectors = []
        for vector in term:
            gain, primitive = normalize(tuple(map(Fraction, vector)))
            scale *= gain
            vectors.append(primitive)
        terms.append((tuple(vectors), scale))
    return terms


def verify(terms):
    coefficients = defaultdict(Fraction)
    for (u, v, w), scale in terms:
        for i, a in enumerate(u):
            if a:
                for j, b in enumerate(v):
                    if b:
                        for k, c in enumerate(w):
                            if c:
                                coefficients[i, j, k] += scale * a * b * c
    expected = {(4*i+j, 4*j+k, 4*i+k): 1
                for i in range(4) for j in range(4) for k in range(4)}
    assert {key: value for key, value in coefficients.items() if value} == expected


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--steps", type=int, default=200)
    parser.add_argument("--restarts", type=int, default=4)
    parser.add_argument("--seed", type=int, default=26)
    parser.add_argument("--peak", type=int, choices=(49, 50, 51), default=49)
    args = parser.parse_args()
    directory = Path(__file__).resolve().parent
    initial = load(directory / "baseline48.json")
    verify(initial)
    assert not group_shared(initial)
    lines = list(attachments(initial))
    print("Collinear triples by mode:", [sum(line[0] == mode for line in lines)
                                         for mode in range(3)], flush=True)
    verify_isolation(initial, lines)
    print("Verified the isolation and factor ranks of all 16 triples.", flush=True)
    randomizer = random.Random(args.seed)
    candidates = {tuple(sorted(initial))}
    original = set(initial)
    visited = set()
    totals = defaultdict(int)
    transitions = 0
    reductions = 0
    joins = 0
    for mode, a, b, c in lines:
        for i, j, k in [(a, b, c), (b, c, a), (c, a, b)]:
            seed = split(initial, mode, i, j, k)
            for _ in range(args.restarts):
                terms = seed
                for step in range(args.steps):
                    if (args.peak > 49 and 48 < len(terms) < args.peak
                            and step % 16 == 0):
                        active = [index for index, term in enumerate(terms)
                                  if term not in original]
                        outside = [index for index, term in enumerate(terms)
                                   if term in original]
                        if active and outside:
                            x = randomizer.choice(active)
                            y = randomizer.choice(outside)
                            m = randomizer.randrange(3)
                            if all(a != b for a, b in zip(terms[x][0], terms[y][0])):
                                terms = join(terms, m, x, y, randomizer.choice((-1, 1)))
                                joins += 1
                                if not totals[len(terms)]:
                                    verify(terms)
                                totals[len(terms)] += 1
                    groups = group_shared(terms)
                    choices = [(m, x, y) for (m, _), indices in groups.items()
                               for x, y in combinations(indices, 2)]
                    if not choices:
                        break
                    if max(abs(scale).numerator.bit_length() for _, scale in terms) > 128:
                        break
                    if max(abs(value).bit_length() for vectors, _ in terms
                           for vector in vectors for value in vector) > 128:
                        break
                    m, x, y = randomizer.choice(choices)
                    if randomizer.randrange(2):
                        x, y = y, x
                    multiplier = randomizer.choice((-2, -1, Fraction(-1, 2),
                                                    Fraction(1, 2), 1, 2))
                    terms = move(terms, m, x, y, multiplier * terms[x][1])
                    transitions += 1
                    totals[len(terms)] += 1
                    if len(terms) > 48:
                        if args.peak == 49:
                            visited.add(tuple(sorted(terms)))
                    elif len(terms) == 48:
                        reductions += 1
                        candidates.add(tuple(sorted(terms)))
                    else:
                        verify(terms)
                        result = [[[
                            int(value) if value.denominator == 1 else str(value)
                            for value in (scale * x if m == 2 else Fraction(x)
                                          for x in v)]
                            for m, v in enumerate(vectors)] for vectors, scale in terms]
                        (directory / "flip-candidate.json").write_text(json.dumps(result))
                        print("Verified candidate of length", len(terms))
                        return
    for terms in candidates:
        verify(terms)
    print("Transitions:", transitions)
    if args.peak == 49:
        print("Distinct 49-product schemes:", len(visited))
    else:
        print("Additional plus transitions:", joins)
        print("Visits by term count:", sorted(totals.items()))
    print("Reductions to 48:", reductions)
    print("Distinct 48-product schemes, including baseline:", len(candidates))


if __name__ == "__main__":
    main()
