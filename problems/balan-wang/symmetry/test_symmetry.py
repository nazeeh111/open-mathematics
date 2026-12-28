"""Checks for the exact verifiers and the optional numerical search."""

import io
import itertools
import json
import math
import shutil
import subprocess
import tempfile
import unittest
from contextlib import redirect_stdout
from fractions import Fraction
from pathlib import Path

import arrays
import ell_bound
import harmonic
import proof
import risk
import second

ROOT = Path(__file__).resolve().parent
try:
    import numpy as np
except ImportError:
    np = None


class Certificates(unittest.TestCase):
    def test_consecutive(self):
        for m in (2, 4, 5, 8, 11, 12, 13, 14, 19):
            lo, hi = proof.consecutive(m)
            self.assertEqual(lo, second.score(m))
            self.assertEqual(hi, lo + 1)

    def test_cosines_overlap(self):
        for m in (2, 5, 12, 18):
            d, b = second.bounds(m)
            for (x, y), (u, v) in zip(proof.cosine(m), b, strict=True):
                self.assertLessEqual(x * d, v * proof.D)
                self.assertLessEqual(u * proof.D, y * d)

    def test_classes(self):
        for m, expected in ((6, 2), (8, 3), (11, 5), (12, 42), (14, 27)):
            entries = list(harmonic.supports(m))
            self.assertEqual(len(entries), expected)
            self.assertEqual(sum(proof.special(m, f) for f in entries), 1)
        self.assertFalse(harmonic.balanced(5, (0, 1, 2, 3)))
        self.assertFalse(harmonic.balanced(5, (0, 1, 3)))

    def test_both_verifiers_reject_corrupt_records(self):
        original = (ROOT / "orders/order-11.json").read_text()
        with tempfile.TemporaryDirectory() as d, redirect_stdout(io.StringIO()):
            path = Path(d) / "trial.json"
            path.write_text(original)
            second.check(path)
            self.assertEqual(proof.verify(6, json.loads(original))[0], 1)
            for fault in (
                "missing",
                "repeat",
                "support",
                "empty",
                "zero",
                "dense",
                "false",
                "negative",
                "mass",
                "mode",
                "boolean",
                "dim",
            ):
                with self.subTest(fault=fault):
                    data = json.loads(original)
                    entries = data["classes"]
                    modes, tests = entries[0]
                    if fault == "missing":
                        entries.clear()
                    elif fault == "repeat":
                        entries.extend(entries.copy())
                    elif fault == "support":
                        modes[-1] = modes[0]
                    elif fault == "empty":
                        tests.clear()
                    elif fault == "zero":
                        tests[0][1] = [0] * 11
                    elif fault == "dense":
                        tests[0][1] = [1] * 11
                    elif fault == "false":
                        tests[:] = [[1, [1] + [0] * 10]]
                    elif fault == "negative":
                        tests[0][0] = -1
                    elif fault == "mass":
                        tests[0][0] = 1.0
                    elif fault == "mode":
                        modes[0] = True
                    elif fault == "boolean":
                        tests[0][1][0] = False
                    elif fault == "dim":
                        data["m"] = 6.0
                    path.write_text(json.dumps(data))
                    with self.assertRaises(ArithmeticError):
                        proof.verify(6, data)
                    with self.assertRaises(ValueError):
                        second.check(path)

    def test_strict_comparison(self):
        # A test at the ceiling gives no separation.
        n, _, u = proof.TABLE[11]
        with self.assertRaises(ArithmeticError):
            proof.check_table(11, n, Fraction(1), Fraction(u, proof.SCALE) ** 2)

    def test_array_substitution(self):
        data = json.loads((ROOT / "arrays/m11.json").read_text())
        exact, lo, _ = arrays.reference(11)
        self.assertEqual(
            arrays.certified(11, data["rows"], exact, lo), (data["lo"], data["den"])
        )
        for bad in ([0] * 11, [1] * 11, [1.0] * 11, [1] * 10, [False] + [1] * 10):
            with self.assertRaises(ArithmeticError):
                arrays.certified(11, [bad] + data["rows"][1:], exact, lo)

    def test_check_metadata(self):
        data = json.loads((ROOT / "arrays/m11.json").read_text())
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / "trial.json"
            for tag, x in (("design", "other"), ("lo", data["lo"] + 1), ("m", 11.0)):
                path.write_text(json.dumps({**data, tag: x}))
                with self.assertRaises(ArithmeticError):
                    arrays.run(11, path, make=True, recalculate=False)
                self.assertEqual(json.loads(path.read_text())[tag], x)

    def test_trace(self):
        self.assertEqual(risk.risk_cap([[1, 0], [0, 1], [1, 0]], 2), Fraction(3, 4))
        for bad in ([[1, 0]] * 3, [[0, 0]] * 3, [[0, True]] * 3):
            with self.assertRaises(ArithmeticError):
                risk.risk_cap(bad, 2)
        self.assertEqual(risk.compare(11, ROOT), (10924, 5436, 2009))

    def test_transfer_rounding(self):
        with self.assertRaises(ArithmeticError):
            ell_bound.div_up(ell_bound.q(1), ell_bound.q(0))
        one = ell_bound.UNIT
        self.assertEqual(ell_bound.div_up(ell_bound.q(1), ell_bound.q(3)), one // 3 + 1)
        self.assertEqual(ell_bound.mul_up(one + 1, one + 1), one + 3)


@unittest.skipIf(np is None, "NumPy needed for independent numerical checks")
class Numerical(unittest.TestCase):
    def test_profile_matches_all_exchanges(self):
        # Direct determinants of the evaluation matrix, without the theta
        # product identity or the dynamic program. The check uses floats.
        for m in range(3, 7):
            x = np.array(
                [
                    [(e.a + e.b) / (2 * proof.D) for e in row]
                    for row in arrays.raw(m, Fraction(4, 5))
                ]
            )
            x /= np.linalg.norm(x, axis=0)
            det = {
                B: abs(np.linalg.det(x[list(B)]))
                for B in itertools.combinations(range(2 * m), m)
            }
            table = ell_bound.profile(m)
            for h in range(2):
                i = h * m
                for y in range(1, 2 * m):
                    j = y % m + (h ^ (y // m)) * m
                    best = max(
                        det[tuple(sorted(set(B) - {i} | {j}))] / q
                        for B, q in det.items()
                        if i in B and j not in B
                    )
                    self.assertTrue(
                        math.isclose(table[h][y] / ell_bound.UNIT, best, rel_tol=3e-11),
                        (m, h, y, best),
                    )
            lo, den = ell_bound.lower(m)
            data = np.array([x[list(B)] for B in det])
            self.assertLessEqual(
                lo / den, np.linalg.svd(data, compute_uv=False).min() + 1e-12
            )

    def test_search_checkpoint(self):
        from harmonic_search import initial

        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / "0000.json"
            path.write_text(json.dumps({"options": {"m": 5}}))
            with self.assertRaisesRegex(ValueError, "settings mismatch"):
                initial(6, None, None, Path(d))

    @unittest.skipUnless(shutil.which("c++"), "C++17 compiler needed")
    def test_native_proposals(self):
        from fast import Oracle
        from harmonic_search import base, evaluate

        with tempfile.TemporaryDirectory() as d:
            lib = Path(d) / "scan.so"
            subprocess.run(
                [
                    "c++",
                    "-std=c++17",
                    "-O2",
                    "-fPIC",
                    "-shared",
                    str(ROOT / "scan.cpp"),
                    "-o",
                    str(lib),
                ],
                check=True,
            )
            oracle = Oracle(lib)
            for m in (4, 5, 6):
                f = next(harmonic.supports(m))
                c, x = base(m, f)
                w = np.array([1 if k == 0 else 2 for k in f]) / m
                sets = oracle.sets(m)
                cuts = oracle.screen(c @ w, sets, keep=1)
                score = evaluate(m, f, cuts, w)[1][0]
                full = x * np.sqrt(np.r_[w, w[m % 2 :]])
                blocks = np.array(
                    [full[list(b)] for b in itertools.combinations(range(2 * m - 1), m)]
                )
                best = np.linalg.svd(blocks, compute_uv=False).min() ** 2
                self.assertAlmostEqual(score, best, places=12)
                with self.assertRaises(ValueError):
                    oracle.screen(c @ w, np.array([1], dtype=np.uint64))


if __name__ == "__main__":
    unittest.main()
