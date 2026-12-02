"""Run with python3 -m unittest -v from this directory."""

import functools
import random
import unittest

from coset_fourier import character, dual_directions, heavy_coset_coefficients


def subspaces(n):
    spaces = {frozenset((0,))}
    for vector in range(1, 1 << n):
        spaces |= {space | {item ^ vector for item in space} for space in spaces}
    return spaces


def best_errors(n, values):
    @functools.cache
    def fit(fixed, assignment):
        leaf = min(
            sum(values[x] == label for x in range(1 << n) if x & fixed == assignment)
            for label in (-1, 1)
        )
        table = [leaf] * ((1 << (n - fixed.bit_count())) + 1)
        for i in range(n):
            bit = 1 << i
            if fixed & bit:
                continue
            left = fit(fixed | bit, assignment)
            right = fit(fixed | bit, assignment | bit)
            for budget in range(2, len(table)):
                for a in range(1, min(len(left), budget)):
                    b = min(len(right) - 1, budget - a)
                    table[budget] = min(table[budget], left[a] + right[b])
        return table

    return fit(0, 0)


class ExtractionTests(unittest.TestCase):
    def test_exhaustive(self):
        checked = 0
        for n in range(4):
            size = 1 << n
            cosets = []
            for space in subspaces(n):
                signatures = {}
                for offset in range(size):
                    signature = tuple(character(offset & w) for w in sorted(space))
                    signatures.setdefault(signature, []).append(offset)
                cosets.extend((sorted(space), signature, frequencies)
                              for signature, frequencies in signatures.items())
            for sign_table in range(1 << size):
                values = [1 - 2 * (sign_table >> x & 1) for x in range(size)]
                fourier = [
                    sum(values[x] * character(x & frequency) for x in range(size))
                    for frequency in range(size)
                ]
                errors = best_errors(n, values)
                for space, signature, frequencies in cosets:
                    violations = sum(
                        values[x ^ w] != values[x] * sign
                        for w, sign in zip(space, signature) for x in range(size)
                    )
                    denominator = size * len(space)
                    for budget in range(1, size + 1):
                        alpha = denominator - 2 * errors[budget] * len(space) - 2 * violations
                        if alpha <= 0:
                            continue
                        checked += 1
                        self.assertTrue(any(
                            abs(fourier[a]) * budget * len(space) >= alpha
                            and (1 << a.bit_count()) * alpha <= budget * denominator
                            for a in frequencies
                        ), (n, sign_table, space, signature, budget))
        print(f"Exhaustive positive-alpha cases: {checked}")

    def test_boundary_examples(self):
        near_constant = [-1] + [1] * 7
        self.assertEqual(best_errors(3, near_constant)[1], 1)
        self.assertEqual(max(abs(sum(v * character(a & x)
                                     for x, v in enumerate(near_constant)))
                             for a in range(8)), 6)
        parity = [character(x) for x in range(8)]
        self.assertEqual(best_errors(3, parity)[7], 1)
        self.assertEqual(best_errors(3, parity)[8], 0)
        self.assertEqual(sum(v * character(x & 7) for x, v in enumerate(parity)), 8)
        self.assertEqual(sum(parity), 0)

    def test_implied_prefix_energies(self):
        basis = (0b101, 0b110)
        directions, kernel = dual_directions(3, basis)
        self.assertEqual([tuple(character(row & col) for row in basis)
                          for col in directions], [(-1, 1), (1, -1)])
        self.assertEqual(kernel, [0b111])
        values = [1, 1, -1, 1, -1, 1, 1, 1]
        offset = 0b100
        g = [value * character(offset & x) for x, value in enumerate(values)]
        for depth in range(3):
            for prefix in range(1 << depth):
                sample_sum = 0
                for x in range(8):
                    for flip in range(1 << depth):
                        difference = 0
                        for i in range(depth):
                            if flip >> i & 1:
                                difference ^= directions[i]
                        for free in (0, kernel[0]):
                            sample_sum += g[x] * g[x ^ difference ^ free] * character(prefix & flip)
                squared_sum = 0
                for suffix in range(1 << (2 - depth)):
                    bits = prefix | (suffix << depth)
                    frequency = (basis[0] if bits & 1 else 0) ^ (basis[1] if bits & 2 else 0)
                    squared_sum += sum(v * character(frequency & x)
                                       for x, v in enumerate(g))**2
                self.assertEqual(sample_sum * 64, squared_sum * 16 * (1 << depth))

    def test_seeded_recovery(self):
        def oracle(x):
            return character(x & 0b111)

        cases = [
            (0b100, (0b101, 0b110), [0b111]),
            (0, (0b101, 0b110), []),
            (0b111, (), [0b111]),
            (0, (), []),
        ]
        for offset, basis, expected in cases:
            self.assertEqual(
                heavy_coset_coefficients(3, oracle, offset, basis, 0.75, 0.01,
                                         random.Random(17)),
                expected,
            )


    def test_multiple_heavy_coefficients_at_threshold(self):
        def majority(x):
            return 1 if x.bit_count() >= 2 else -1

        recovered = heavy_coset_coefficients(
            3, majority, 0, (1, 2, 4), 0.5, 0.01, random.Random(19),
        )
        self.assertEqual(set(recovered), {1, 2, 4, 7})


if __name__ == "__main__":
    unittest.main()
