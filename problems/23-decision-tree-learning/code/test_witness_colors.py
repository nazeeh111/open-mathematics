"""Check the witness-color argument by exhaustive small partial covers."""
from itertools import combinations, product
import unittest


def consistent(left, right):
    return all(i not in right or right[i] == v for i, v in left.items())


def compile_cover(zeros, ones, fixed):
    """Return (queried blocks, child subtrees), or the forced Boolean color."""
    zeros = [w for w in zeros if consistent(w, fixed)]
    ones = [w for w in ones if consistent(w, fixed)]
    if not zeros:
        return 1
    if not ones:
        return 0
    if any(w.items() <= fixed.items() for w in ones):
        return 1
    fresh = sorted(zeros[0].keys() - fixed.keys())
    if not fresh:
        return 0
    return fresh, {
        values: compile_cover(zeros, ones, fixed | dict(zip(fresh, values)))
        for values in product(range(3), repeat=len(fresh))
    }


class WitnessColors(unittest.TestCase):
    def test_partial_covers(self):
        witnesses = [{0: 0, 1: 1}, {2: 1, 3: 1}, {0: 2, 2: 2},
                     {1: 0, 3: 0}, {0: 1}, {2: 0}, {1: 2, 3: 2}]
        checked = 0
        for roles in product(range(3), repeat=len(witnesses)):
            zeros = [w for w, r in zip(witnesses, roles) if r == 1]
            ones = [w for w, r in zip(witnesses, roles) if r == 2]
            if not zeros or not ones or any(consistent(a, b) for a in zeros for b in ones):
                continue
            tree = compile_cover(zeros, ones, {})
            for x in product(range(3), repeat=4):
                node = tree
                queries = 0
                while isinstance(node, tuple):
                    indices, branches = node
                    queries += len(indices)
                    node = branches[tuple(x[i] for i in indices)]
                self.assertLessEqual(queries, 4)
                for color, group in enumerate((zeros, ones)):
                    if any(all(x[i] == v for i, v in w.items()) for w in group):
                        self.assertEqual(node, color)
            checked += 1
        self.assertGreater(checked, 50)

    def test_matching(self):
        edges = list(product(range(3), repeat=2))
        def disjoint(a, b):
            return all(x != y for x, y in zip(a, b))
        for triple in combinations(edges, 3):
            if all(disjoint(a, b) for a, b in combinations(triple, 2)):
                for edge in edges:
                    self.assertTrue(any(disjoint(edge, t) for t in triple))
