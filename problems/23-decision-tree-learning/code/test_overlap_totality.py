"""Small exact check of the independent pigeonhole totality construction."""
from fractions import Fraction
from itertools import combinations, product
import unittest


class PigeonTotality(unittest.TestCase):
    def test_cover_and_transcript_ratio(self):
        holes = 4
        depth = 3
        words = list(product(range(holes), repeat=holes + 1))
        self.assertTrue(all(any(x[i] == x[j] for i, j in combinations(range(holes+1), 2))
                            for x in words))
        def adaptive_trace(x):
            visited = []
            i = 0
            for _ in range(depth):
                visited.append((i, x[i]))
                fresh = [j for j in range(holes+1) if j not in dict(visited)]
                i = fresh[x[i] % len(fresh)]
            return tuple(visited)
        counts = {}
        for x in words:
            trace = adaptive_trace(x)
            counts[trace] = counts.get(trace, 0) + 1
        def distinct(trace):
            return len({v for _, v in trace}) == depth
        no_collision = Fraction(sum(c for tr, c in counts.items() if distinct(tr)), len(words))
        self.assertEqual(no_collision, Fraction(3, 8))
        tilted = Fraction(1, holes * (holes-1) * (holes-2))
        for trace, count in counts.items():
            if distinct(trace):
                self.assertEqual(tilted * no_collision, Fraction(count, len(words)))
