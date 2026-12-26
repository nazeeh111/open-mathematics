"""Small exact comparisons and a separate direct numerical check."""

import unittest
from itertools import combinations, product
from math import sqrt

from weights import bracket
from realize import realize


def direct(A, m):
    # Check the real cube norm without using interpolation signs or rotations.
    maximum = 0
    for ids in combinations(range(len(A)), m):
        mat = [A[i] + [float(i == j) for j in ids] for i in ids]
        for k in range(m):
            j = max(range(k, m), key=lambda i: abs(mat[i][k]))
            mat[j], mat[k] = mat[k], mat[j]
            pivot = mat[k][k]
            mat[k] = [v / pivot for v in mat[k]]
            for l in range(m):
                if l != k:
                    mat[l] = [
                        a - mat[l][k] * b for a, b in zip(mat[l], mat[k], strict=True)
                    ]
        for s in product([-1, 1], repeat=m):
            val = sum(
                sum(u * v for u, v in zip(r[m:], s, strict=True)) ** 2 for r in mat
            )
            maximum = max(maximum, val)
    return 1 / sqrt(maximum)


class TestWeights(unittest.TestCase):
    def test_closed_forms(self):
        for n in range(3, 12):
            q = bracket(n, n - 1)
            d = q["den"]
            a, b = q["tau_infinity"]
            self.assertTrue((n - 1) * a <= d <= (n - 1) * b)
            a, b = q["tau_2"]
            self.assertTrue((n - 1) * a * a <= d * d <= (n - 1) * b * b)
            for key in ("weights_2", "weights_infinity"):
                for a, b in q[key]:
                    self.assertTrue((n - 1) * a <= d <= (n - 1) * b)
        for n in range(4, 12):
            q = bracket(n, 2)
            self.assertEqual(q["weights_2"], q["weights_infinity"])
        self.assertEqual(
            bracket(5, 3, 17)["tau_2"], [35857017363628716, 35857017363628717]
        )
        self.assertEqual(bracket(7, 4, 14)["tau_2"][0], 15270237237031)
        self.assertEqual(bracket(7, 4, 14)["tau_infinity"][0], 7941680184852)

    def test_direct(self):
        for n in range(3, 9):
            for m in range(2, min(n, 6)):
                q = bracket(n, m)
                for k in ("2", "infinity"):
                    arr = list(realize(n, m, k))
                    for row in arr:
                        self.assertAlmostEqual(sum(x * x for x in row), 1, 13)
                    if k == "infinity":
                        self.assertAlmostEqual(
                            direct(arr, m), q["tau_infinity"][0] / q["den"], 12
                        )

    def test_precision_and_invalid(self):
        for n, m in ((7, 4), (13, 8), (19, 10), (32, 5), (38, 19)):
            a = bracket(n, m, 14)
            b = bracket(n, m, 25)
            for name in ("tau_2", "tau_infinity"):
                self.assertLessEqual(a[name][0] * 10**11, b[name][0])
                self.assertGreaterEqual(a[name][1] * 10**11, b[name][1])
        for v in [(2, 2), (5, 1), (2.3, 2), (4, 3, False), (40, 21, 2)]:
            with self.assertRaises(ValueError):
                bracket(*v)


if __name__ == "__main__":
    unittest.main()
