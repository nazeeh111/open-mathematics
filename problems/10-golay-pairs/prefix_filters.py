"""Exact Gaussian prefix lifts for bounded-degree binary reciprocal filters.

Separate supplement; imports the elementary Gaussian operations in low_degree.py.
No raw fold search is launched. The default run completes the degree-four case list.
"""
from fractions import Fraction
from itertools import product
from math import gcd, lcm
import json
from collections import deque
import low_degree as L

ZERO = Fraction(0), Fraction(0)
ONE = Fraction(1), Fraction(0)
I = Fraction(0), Fraction(1)


def solve_gaussian(matrix, rhs):
    size = len(rhs)
    rows = [list(row) + [value] for row, value in zip(matrix, rhs)]
    determinant = ONE
    for col in range(size):
        pivot = next((j for j in range(col, size) if rows[j][col] != ZERO), None)
        assert pivot is not None  # Also justified by the real symmetric Hankel proof.
        if pivot != col:
            rows[pivot], rows[col] = rows[col], rows[pivot]
            determinant = L.scale(determinant, -1)
        value = rows[col][col]
        determinant = L.multiply(determinant, value)
        rows[col] = [L.divide(x, value) for x in rows[col]]
        for j in range(size):
            if j == col:
                continue
            value = rows[j][col]
            rows[j] = [L.add(x, L.scale(L.multiply(value, y), -1))
                       for x, y in zip(rows[j], rows[col])]
    assert all(x.denominator == 1 for x in determinant)
    return tuple(row[-1] for row in rows), determinant


def cases(degree):
    size = degree - 1
    for bits in product((-1, 1), repeat=2 * size + 1):
        sigma = bits[0]
        a, b = (1,) + bits[1:size+1], (sigma,) + bits[size+1:]
        def coefficient(poly, index):
            return poly[index] if 0 <= index < len(poly) else 0
        matrix = [[(Fraction(coefficient(a, j-degree+t)),
                    Fraction(-coefficient(b, j-t)))
                   for t in range(1, degree)] for j in range(1, degree)]
        rhs = [(Fraction(0), Fraction(b[j] - sigma * a[j]))
               for j in range(1, degree)]
        # T is truncated multiplication by B/A. J*T is symmetric Hankel.
        ratio = []
        for j in range(size):
            ratio.append(b[j] - sum(a[k] * ratio[j-k] for k in range(1, j+1)))
        hankel = [[ratio[size-1-i-j] if i+j < size else 0
                   for j in range(size)] for i in range(size)]
        assert hankel == [list(row) for row in zip(*hankel)]
        middle, determinant = solve_gaussian(matrix, rhs)
        lift = (ONE,) + middle + (L.scale(I, sigma),)
        for row, value in zip(matrix, rhs):
            result = ZERO
            for x, y in zip(row, middle):
                result = L.add(result, L.multiply(x, y))
            assert result == value
        norm = int(determinant[0] ** 2 + determinant[1] ** 2)
        assert norm > 0
        yield dict(sigma=sigma, a=a, b=b, matrix=matrix, rhs=rhs,
                   lift=lift, determinant_norm=norm)


def coefficient_prime_bound(lifts):
    norms = set()
    denominators = set()
    content_primes = set()
    for lift in lifts:
        denominator, w = L.integer_lift(lift)
        denominators.add(denominator)
        values = {(0, 0)}
        for reciprocal, ordinary in zip(reversed(w), w):
            choices = {(0, 0)} | {
                L.add(L.scale(reciprocal, a), L.scale(L.multiply(I, ordinary), -b))
                for a, b in L.LETTERS
            }
            values = {L.add(x, y) for x in values for y in choices}
        common = 0
        for x, y in values:
            common = gcd(common, gcd(abs(int(x)), abs(int(y))))
        assert common > 0
        content_primes.update(L.prime_factors(common))
        for x, y in values:
            if x or y:
                norms.add(int((x // common) ** 2 + (y // common) ** 2))
    primes = content_primes | set().union(*(L.prime_factors(n) for n in norms))
    return sorted(p for p in primes if p % 4 == 1), sorted(denominators), max(norms)


def field_solutions(record, p, root):
    matrix = [[int(x + root * y) % p for x, y in row]
              for row in record['matrix']]
    rhs = [int(x + root * y) % p for x, y in record['rhs']]
    size = len(rhs)
    rows = [row[:] + [b] for row, b in zip(matrix, rhs)]
    pivots = []
    for col in range(size):
        pivot = next((j for j in range(len(pivots), size) if rows[j][col]), None)
        if pivot is None:
            continue
        target = len(pivots)
        rows[target], rows[pivot] = rows[pivot], rows[target]
        inverse = pow(rows[target][col], -1, p)
        rows[target] = [x * inverse % p for x in rows[target]]
        for j in range(size):
            if j != target:
                factor = rows[j][col]
                rows[j] = [(a - factor * b) % p for a, b in zip(rows[j], rows[target])]
        pivots.append(col)
    if any(not any(row[:size]) and row[-1] for row in rows):
        if record['determinant_norm'] % p == 0:
            assert not any(all(sum(a*b for a, b in zip(row, values)) % p == b
                               for row, b in zip(matrix, rhs))
                           for values in product(range(p), repeat=size))
        return set(), None
    free = [j for j in range(size) if j not in pivots]
    assert p ** len(free) <= 100000  # This supplement never launches a large case.
    solutions = set()
    for assignment in product(range(p), repeat=len(free)):
        values = [0] * size
        for j, value in zip(free, assignment):
            values[j] = value
        for row, pivot in zip(rows, pivots):
            values[pivot] = (row[-1] - sum(row[j] * values[j] for j in free)) % p
        assert all(sum(a*b for a, b in zip(row, values)) % p == b
                   for row, b in zip(matrix, rhs))
        solutions.add((1,) + tuple(values) + (record['sigma'] * root % p,))
    if record['determinant_norm'] % p:
        assert solutions == {L.reduce_filter(record['lift'], p, root)}
    else:
        brute = {(1,) + values + (record['sigma'] * root % p,)
                 for values in product(range(p), repeat=size)
                 if all(sum(a*b for a, b in zip(row, values)) % p == b
                        for row, b in zip(matrix, rhs))}
        assert solutions == brute
    return solutions, len(free)


def shortest_word(automaton):
    initial, _, outgoing, _, final = automaton
    pending = deque([initial])
    previous = {initial: None}
    while pending:
        state = pending.popleft()
        if state in final and state != initial:
            word = []
            while previous[state] is not None:
                state, letter = previous[state]
                word.append(letter)
            return list(reversed(word))
        for letter, target in outgoing[state]:
            if target not in previous:
                previous[target] = state, letter
                pending.append(target)
    return None


def classify_degree_four(records, primes):
    admitted, mirrored = set(), set()
    for p in primes:
        for root in range(1, p):
            if root * root % p != p - 1:
                continue
            filters, nullities = set(), set()
            for record in records:
                values, dimension = field_solutions(record, p, root)
                filters.update(w for w in values if any(w[1:-1]))
                nullities.add(dimension)
            hits, mirror_hits, lengths = 0, 0, set()
            for w in sorted(filters):
                automaton = L.graph(w, p, root)
                word = shortest_word(automaton)
                if word is None:
                    continue
                hits += 1
                lengths.add(len(word))
                assert len(word) % p == 0
                for j in range(len(word) + 4):
                    assert sum(w[4-k] * word[j-k][0] - root * w[k] * word[j-k][1]
                               for k in range(5) if 0 <= j-k < len(word)) % p == 0
                paired, _ = L.paired_bfs(automaton, 3)
                assert (paired is not None) == L.paired_bottom_up(automaton, 3)
                if paired is not None:
                    L.verify_word(paired, w, p, root)
                    mirror_hits += 1
                    if len(paired) == 2*p:
                        assert all(sum(a[j]*a[j+k] for a in zip(*paired)
                                       for j in range(len(paired)-k)) == 0
                                   for k in range(1, len(paired)))
                print(json.dumps(dict(type='admitted_filter', prime=p, root=root,
                                      coefficients=w, shortest_length=len(word),
                                      mirrored_length=len(paired) if paired else None)), flush=True)
            if hits:
                admitted.add(p)
            if mirror_hits:
                mirrored.add(p)
            print(json.dumps(dict(type='degree_four_language', prime=p, root=root,
                                  filters=len(filters), admitted_filters=hits,
                                  mirror_admitted_filters=mirror_hits,
                                  shortest_word_lengths=sorted(lengths),
                                  prefix_nullities=sorted(str(x) for x in nullities))), flush=True)
            if p == 5 and root == 2:
                assert (1, 3, 0, 1, 2) in filters
    assert admitted == mirrored == {5}
    print(json.dumps(dict(type='degree_four_complete', primes_admitting_finite_binary_words=sorted(admitted),
                          primes_admitting_mirrored_words=sorted(mirrored))), flush=True)


def main():
    for degree, expected in ((2, L.quadratic_lifts()), (3, L.cubic_lifts())):
        lifts = {case['lift'] for case in cases(degree)}
        if degree == 2:
            lifts = {w for w in lifts if any(v != ZERO for v in w[1:-1])}
        assert lifts == expected
    records = list(cases(4))
    lifts = {record['lift'] for record in records}
    exceptional = set().union(*(L.prime_factors(c['determinant_norm']) for c in records))
    exceptional = sorted(p for p in exceptional if p % 4 == 1)
    regular, denominators, largest = coefficient_prime_bound(lifts)
    print(json.dumps(dict(type='degree_four_prefixes', prefixes=len(records), lifts=len(lifts),
                          determinant_norms=sorted({c['determinant_norm'] for c in records}),
                          determinant_exception_primes=exceptional, denominators=denominators,
                          regular_candidate_primes=regular, maximum_local_norm=largest)), flush=True)
    classify_degree_four(records, sorted(set(regular) | set(exceptional)))


if __name__ == '__main__':
    main()
