"""Regression tests for untrusted certificate input and partitioning."""
import io
from unittest.mock import patch
import unittest
from pathlib import Path

import audit
import emit


class Certificates(unittest.TestCase):
    def reject(self, text):
        with self.assertRaises((ValueError, RuntimeError)):
            audit.verify(io.StringIO(text))

    def test_invalid_indices(self):
        # Slot 38 is the signed variable p_19, not a square. It may be negative.
        self.reject("S 19 -1\nL 0 38 1048576 1200 19 1\n")
        for tag, limit in [(0, 20), (1, 20), (2, 20), (3, 20), (7, 4), (8, 4),
                           (13, 28), (1000, 20), (1100, 20), (1200, 20),
                           (2000, 72), (3000, 48)]:
            for invalid in [-1, limit]:
                with self.assertRaises(ValueError):
                    audit.validate(tag, invalid)
        self.reject("A -1\n")
        self.reject("B 0 -1 0 1 2 3\nE\n")

    def test_closed_subinterval(self):
        # Test signed arithmetic on a contradictory pair of endpoints,
        # then check that the same combination fails at the root.
        x = emit.initial()
        x[1][1] = x[0][1]-1
        leaf = "L 1100 1 1 1200 1 1\n"
        self.assertEqual(audit.verify(io.StringIO(leaf), x)['leaves'], 1)
        self.reject(leaf)
        self.reject("L 0 0 -1\n")

    def test_partition(self):
        # Only an emitter stress test. These leaves cannot prove a theorem.
        text = "L 0 0 1\n"
        for _ in range(16):
            text = "S 1 0\n"+text+text
        files = {}

        def measure(_export, name, source):
            files[name] = (source.count("import GTZ.Generated."), len(source.encode()))

        with patch.object(emit.Export, "put", measure):
            emit.Export(Path.cwd()).write(emit.read(io.StringIO(text)))
        self.assertGreater(len(files), 256)
        self.assertEqual(files["Root.lean"][0], 1)
        self.assertLessEqual(max(n for n, _ in files.values()), 80)
        self.assertLess(max(size for _, size in files.values()), 256*1024)


if __name__ == "__main__":
    unittest.main()
