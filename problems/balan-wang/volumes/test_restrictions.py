"""Checks on measured input directions, raw and normalized weighting, and saved progress."""

import importlib.util
import json
import unittest
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory

import restrict

BASE = Path(__file__).resolve().parent
src = importlib.util.spec_from_file_location("verify_restrictions", BASE / "verify.py")
checker = importlib.util.module_from_spec(src)
src.loader.exec_module(checker)


class TestRestrictions(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.record = json.loads((BASE / "examples/m5-refined.json").read_text())
        cls.rows = cls.record["rows"]

    def test_actual_input(self):
        self.assertEqual(restrict.analyze(self.rows), self.record)
        checker.verify(self.record)
        self.assertEqual(self.record["top_bin"], [[5, 0]])

    def test_changes(self):
        for field in ("minimum_gap", "maximum_gap"):
            z = deepcopy(self.record)
            z[field][0] += 1
            with self.assertRaises(ValueError):
                checker.verify(z)
        for step in (-1, 1):
            z = deepcopy(self.record)
            z["cases"][0]["lo"] += step
            with self.assertRaisesRegex(ValueError, "endpoint"):
                checker.verify(z)
        z = deepcopy(self.record)
        z["initial"]["ratios"][1] = [1, 1]
        with self.assertRaisesRegex(ValueError, "ratio endpoint"):
            checker.verify(z)
        z = deepcopy(self.record)
        z["cases"][0]["pivot"] = False
        with self.assertRaisesRegex(ValueError, "case order"):
            checker.verify(z)
        z = deepcopy(self.record)
        z["cases"].pop()
        with self.assertRaisesRegex(ValueError, "ordered"):
            checker.verify(z)
        z = deepcopy(self.record)
        z["top_bin"] = [[0, 5]]
        with self.assertRaisesRegex(ValueError, "top bin"):
            checker.verify(z)

    def test_raw(self):
        rows = [[x**k for k in range(5)] for x in range(-4, 5)]
        r = restrict.analyze(rows, 8, raw_input=True)
        checker.verify(r)
        # Scaling one original row affects the raw subspace but
        # preserves the score for input directions.
        rows[2] = [17 * v for v in rows[2]]
        s = restrict.analyze(rows, 8, raw_input=True)
        checker.verify(s)
        self.assertNotEqual(s["initial"], r["initial"])
        s["format"] = "bw-restrictions-v1"
        with self.assertRaises(ValueError):
            checker.verify(s)
        a = restrict.analyze(rows, 8)
        rows[2] = [-3 * v for v in rows[2]]
        b = restrict.analyze(rows, 8)
        for field in ("initial", "cases", "top_bin"):
            self.assertEqual(a[field], b[field])

    def test_restart(self):
        with TemporaryDirectory() as td:
            folder = Path(td)
            rec = restrict.analyze(self.rows, checkpoint=folder)
            self.assertEqual(rec, self.record)
            parts = list(folder.glob("*/*.json"))
            self.assertEqual(len(parts), 72)
            content = parts[-1].read_bytes()
            stamp = parts[0].stat().st_mtime_ns
            parts[-1].unlink()
            self.assertEqual(
                restrict.analyze(self.rows, checkpoint=folder), self.record
            )
            self.assertEqual(parts[-1].read_bytes(), content)
            self.assertEqual(stamp, parts[0].stat().st_mtime_ns)
            path = folder / "fresh.json"
            restrict.commit(path, b"first")
            restrict.commit(path, b"first")
            with self.assertRaisesRegex(ValueError, "different existing"):
                restrict.commit(path, b"second")
            self.assertEqual(path.read_bytes(), b"first")
            # A private checkpoint is an optimization, never the final verifier.
            one = json.loads(content)
            one["record"]["lo"] += 1
            parts[-1].write_bytes(restrict.raw(one))
            with self.assertRaisesRegex(ValueError, "damaged checkpoint"):
                restrict.analyze(self.rows, checkpoint=folder)
            parts[-1].write_bytes(restrict.packed(one["record"], parts[-1].parent))
            with self.assertRaises(ValueError):
                checker.verify(restrict.analyze(self.rows, checkpoint=folder))

    def test_invalid(self):
        with self.assertRaisesRegex(ValueError, "at least five"):
            restrict.analyze([[i**j for j in range(4)] for i in range(7)])
        bad = deepcopy(self.rows)
        bad[-1] = bad[0]
        with self.assertRaisesRegex(ValueError, "full spark"):
            restrict.analyze(bad)
        with self.assertRaisesRegex(ValueError, "digits"):
            restrict.analyze(self.rows, 1)


if __name__ == "__main__":
    unittest.main()
