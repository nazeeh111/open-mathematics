"""Exercise both exact certificates, including equality and rejection tests."""
import json
import unittest
from fractions import Fraction as Q
from pathlib import Path

from audit_tail import audit, below, polynomial, spectrum
from check_tail import certify, exceeds, resolvent


class Tail(unittest.TestCase):
    def setUp(self):
        self.demo = {"format": "bw-direction-v1", "rows": [[1, 0], [0, 1], [1, 1]],
                     "lo": 541196100, "hi": 541196101, "den": 10**9, "witness": [0, 2]}

    def test_double_root(self):
        p = polynomial([[3, 0], [0, -5]])
        self.assertEqual(p, [225, -450, 225])
        self.assertEqual(below(p, 1, 1), (0, True))
        self.assertEqual(below(p, 3, 2), (2, False))
        self.assertEqual(spectrum(p, 100), [100, 100])
        # For a repeated unit eigenvalue and q=1/3, the tail is exactly 1/2.
        h = [[9, 0], [0, 25]]
        z = Q(1, 3)
        total = resolvent(h, z)
        self.assertEqual(total, 1)
        self.assertFalse(exceeds(h, z, total, Q(1, 2)))
        self.assertFalse(exceeds(h, z, total, Q(1)))
        self.assertTrue(exceeds(h, z, total, Q(49, 100)))

    def test_sharp_cap(self):
        r = certify(self.demo)
        self.assertEqual((r["lo"], r["hi"], r["den"]), (414213, 414214, 10**6))
        self.assertEqual(r["witness"], [0, 1])
        self.assertFalse(audit(self.demo, r, unique=True)["strict_cap"])
        self.assertEqual(certify(dict(self.demo, rows=[[0, 3], [2, 0], [-3, -3]])), r)

    def test_fail_closed(self):
        rec = certify(self.demo)
        for key, val in (("lo", 541196101), ("hi", 541196100), ("den", True),
                         ("lo", 1.0), ("rows", [[1, 1], [1, 0], [0, 0]]),
                         ("rows", [[1, 0], [0, 1], [-1, 0]]),
                         ("rows", [[True, 0], [0, 1], [1, 1]]),
                         ("witness", [0, 1]), ("witness", [0, 0])):
            bad = dict(self.demo, **{key: val})
            with self.subTest(key=key, val=val), self.assertRaises(ValueError):
                certify(bad)
            with self.subTest(key=key, val=val), self.assertRaises(ValueError):
                audit(bad, rec)
        for key, val in (("lo", 414214), ("hi", 414213), ("blocks", 2), ("witness", [0, 2]),
                         ("witness", [False, 1]), ("dimension", 2.0), ("den", -1)):
            with self.subTest(key=key, val=val), self.assertRaises(ValueError):
                audit(self.demo, dict(rec, **{key: val}))
        with self.assertRaises(ValueError):
            certify(self.demo, digits=True)
        with self.assertRaises(ValueError):
            audit(self.demo, rec, bits=1)

    def test_supplied_array(self):
        path = Path(__file__).resolve().parent
        frame = json.loads((path.parent / "certificates/frames/m4.json").read_bytes())
        rec = json.loads((path / "tail.jsonl").read_bytes().splitlines()[0])
        self.assertEqual(certify(frame), rec)
        self.assertTrue(audit(frame, rec, unique=True)["strict_cap"])
        with self.assertRaises(ValueError):
            audit(frame, dict(rec, hi=rec["lo"], lo=rec["lo"] - 1))
        with self.assertRaises(ValueError):
            audit(frame, dict(rec, lo=rec["hi"], hi=rec["hi"] + 1))
