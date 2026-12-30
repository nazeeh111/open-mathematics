"""Positive and adverse tests of integer certificates for a fixed array."""
import csv
import io
import json
from contextlib import redirect_stdout
from copy import deepcopy
from fractions import Fraction as Q
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

import audit_scores as second
import check_equalize as audit
from check_extrapolation import minors
from compare_weights import compare
import equalize as fit


HERE = Path(__file__).resolve().parent
M = [[2, 0], [1, 2], [0, -1]]


class Weights(unittest.TestCase):
    def test_triangle(self):
        # Equal absolute components of the left kernel are optimal.
        x = fit.optimize(M, digits=15)
        self.assertEqual(fit.verify(x, M), audit.audit(x, M, digits=15))
        self.assertLessEqual(2*x["lo"]**2, x["den"]**2)
        self.assertGreaterEqual(2*x["hi"]**2, x["den"]**2)
        low, high, _, checks = audit.assess(M, [1, 4, 16])
        self.assertEqual((low, high, checks), (Q(1, 2), Q(1, 2), 6))

    def test_source_and_endpoints(self):
        obj = audit.read(HERE/"weights/random-4.json")
        original = audit.read(HERE.parent/"orbits/unit/random-4.json")["rows"]
        for f in (audit.audit, fit.verify):
            self.assertEqual(f(obj, original), 4*comb(7, 4))
            with self.assertRaises(ValueError):
                f(obj, original[::-1])
            for k, v in [('lo', obj['hi']), ('hi', obj['lo']), ('den', True),
                         ('weights', [1]*7), ('weights', [1.0]*7), ('extra', 1)]:
                with self.subTest(key=k), self.assertRaises(ValueError):
                    f(dict(obj, **{k:v}))
            for val in (0, -1, True):
                z = deepcopy(obj)
                z['weights'][2] = val
                with self.assertRaises(ValueError):
                    f(z)

    def test_reject_dependence(self):
        for rows in ([], [[1]], M[:2], M+[M[0]], M+[[False, 1]], M+[[1]],
                     [[1, 0], [2, 0], [4, 0]]):
            with self.subTest(rows=rows):
                with self.assertRaises(ValueError):
                    fit.optimize(rows)
                with self.assertRaises(ValueError):
                    list(audit.readings(rows))

    def test_last_proposal(self):
        src = HERE.parent/"orbits/unit/free-4.json"
        rows = fit.read(src)["rows"]
        with TemporaryDirectory() as t, redirect_stdout(io.StringIO()):
            dst = Path(t)/"one.json"
            fit.run(src, dst, 1, 1)
            record = audit.read(dst)
            audit.audit(record, rows, digits=1)
            self.assertEqual((record["lo"], record["hi"], record["den"]), (2, 3, 10))
        more = fit.optimize(rows, 12, 1)
        self.assertNotEqual(more["weights"], [1]*len(rows))
        self.assertEqual(audit.audit(more, rows), 140)

    def test_resume(self):
        with TemporaryDirectory() as t, redirect_stdout(io.StringIO()):
            root = Path(t)
            src, partial, done = (root/(s+'.json') for s in ('src', 'partial', 'done'))
            rows = fit.read(HERE.parent/"orbits/unit/random-4.json")["rows"]
            src.write_text(json.dumps(dict(rows=rows)))
            with self.assertRaises(SystemExit):
                fit.run(src, partial, 10, 1)
            saved = partial.read_bytes()
            with self.assertRaises(ValueError):
                fit.run(src, partial, 10, 20)
            fit.run(src, done, 10, 40, partial)
            finished = done.read_bytes()
            audit.audit(audit.read(done), rows, digits=10)
            fit.run(src, done, 10, 1)
            with self.assertRaises(ValueError):
                fit.run(src, done, 12, 8)
            self.assertEqual(finished, done.read_bytes())
            self.assertEqual(saved, partial.read_bytes())
            src.write_text('{"rows":[],"rows":[]}')
            for f in (audit.read, fit.read):
                with self.assertRaises(ValueError):
                    f(src)

    def test_gram_vs_exchange(self):
        with (HERE/'weights.csv').open(newline="") as f:
            record, = (r for r in csv.DictReader(f)
                       if r['case'] == "free-4" and r['candidate'] == 'sum weights')
        obj = audit.read(HERE/"weights/free-4.json")
        A, w = obj["rows"], obj["weights"]
        p = minors(A)
        h = compare(A, w, list(audit.readings(A)), 9)
        self.assertEqual({k:str(v) for k, v in h.items()}, {k:record[k] for k in h})
        second.check_row(A, p, w, record)
        for key in ("R", "sum", "euclidean", "capped_sum", "capped_euclidean", "blocks"):
            for d in (-2, 2):
                broken = {**record, key:str(int(record[key])+d)}
                with self.subTest(key=key, d=d), self.assertRaises(ValueError):
                    second.check_row(A, p, w, broken)
        with self.assertRaises(ValueError):
            second.check_row(A, p, w, dict(record, witness="0 1 2 2"))

    def test_integral_normal(self):
        # A zero pivot in the first column must leave the first coordinate free.
        self.assertEqual(list(map(abs, audit.normal([[0, 2, -4], [0, 1, -1]]))), [1, 0, 0])
        with self.assertRaises(ValueError):
            audit.normal([[1, 2, 3], [2, 4, 6]])
