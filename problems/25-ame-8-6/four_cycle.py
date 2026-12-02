"""Exact four-copy positivity on the commuting local C4 subgroup."""
from collections import Counter
from fractions import Fraction
from functools import cache
from math import gcd

from enumerator_three import D, N, GROUP, cycle_count, fixed_moment, inventories, inverse, multiply, orbit_map


@cache
def shifts(word):
    return tuple(tuple(word[(s * i + k) % 4] for i in range(4))
                 for s in (1, -1) for k in range(4))


@cache
def canonical(word):
    return min(shifts(word))


@cache
def lower_moments():
    return orbit_map()


def largest_three(word):
    rep = lower_moments()[word]
    known = fixed_moment(rep)
    if known is not None:
        return known
    return max(Fraction(1, D**sum(c * (3 - cycle_count(multiply(inverse(g), h)))
                                  for c, h in zip(rep, GROUP)))
               for g in GROUP)


def splice(shift):
    # Remove source and target 0 after using a common translation to center at I.
    mapping = tuple((i + shift) % 4 for i in range(4))
    target_of_removed = mapping[0]
    return tuple((mapping[i] or target_of_removed) - 1 for i in range(1, 4))


@cache
def prescribed(word):
    values = set()
    for centered in shifts(word):
        if centered[1] == centered[3] == 0:
            values.add(Fraction(1, D**(2 * min(centered[0], centered[2]))))
        if centered[0] < 4:
            continue
        counts = [0] * 6
        for k, multiplicity in enumerate(centered):
            counts[GROUP.index(splice(k))] += multiplicity
        values.add(largest_three(tuple(counts)) / D**(N - centered[0]))
    assert len(values) <= 1, (word, values)
    return next(iter(values), None)


def largest_guess(word):
    return Fraction(1, D**min(sum(count * (4 - gcd(i, 4))
                                  for i, count in enumerate(centered))
                              for centered in shifts(word)))


def fourier_coeffs(frequency):
    # Exact Gaussian integers carried in Python complex numbers. Each integer
    # coefficient has magnitude at most 4**N, within the exact float range.
    polynomial = {(0, 0, 0, 0): 1}
    for character, count in enumerate(frequency):
        for _ in range(count):
            step = Counter()
            for inventory, coefficient in polynomial.items():
                for label in range(4):
                    word = list(inventory)
                    word[label] += 1
                    step[tuple(word)] += coefficient * (1j ** ((character * label) % 4))
            polynomial = step
    reduced = Counter()
    for word, c in polynomial.items():
        reduced[canonical(word)] += c
    assert all(c.imag == 0 and c.real.is_integer() for c in reduced.values())
    return {word: int(c.real) for word, c in reduced.items() if c}


def main():
    inv = list(inventories(N, 4))
    reps = sorted({canonical(word) for word in inv})
    fixed = {word: prescribed(word) for word in reps}
    free = [word for word in reps if fixed[word] is None]
    tested_frequencies = [f for f in inv if sum(i * c for i, c in enumerate(f)) % 4 == 0]
    zeros = [f for f in inv if f not in tested_frequencies]
    assert all(not fourier_coeffs(f) for f in zeros)
    rows = {freq: fourier_coeffs(freq) for freq in tested_frequencies}
    print("orbits:", len(reps), "free:", free)
    print("Fourier inventories:", len(rows), "forced zero:", len(zeros))
    for name, guess in [("largest", largest_guess), ("zero", lambda _: Fraction())]:
        assignment = {w: fixed[w] if fixed[w] is not None else guess(w) for w in reps}
        minima = min((sum(c * assignment[w] for w, c in row.items()), freq)
                     for freq, row in rows.items())
        print(name, "minimum", minima)
        if minima[0] >= 0:
            print("witness", [(w, assignment[w]) for w in free])


if __name__ == "__main__":
    main()
