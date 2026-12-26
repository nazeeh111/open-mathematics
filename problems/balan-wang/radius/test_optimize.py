"""Optional numerical check of the search derivative, separate from proof tests."""

import unittest
from importlib.util import find_spec


@unittest.skipUnless(
    find_spec("numpy") and find_spec("scipy"), "requires NumPy and SciPy"
)
class DerivativeTest(unittest.TestCase):
    def test_checkpoint(self):
        import io
        import json
        import tempfile
        from contextlib import redirect_stdout
        from copy import deepcopy
        from pathlib import Path

        import channels
        import optimize

        rec = json.loads((Path(__file__).parent / "refined/m5.json").read_text())
        start = rec["search"]["start_rows"]
        with tempfile.TemporaryDirectory() as tmp, redirect_stdout(io.StringIO()):
            source = Path(tmp) / "before.json"
            output = Path(tmp) / "after.json"
            source.write_text(
                json.dumps({"format": "integer-directions", "rows": start})
            )
            output.write_text(json.dumps(rec))
            original = output.read_bytes()
            optimize.run(source, output)
            self.assertEqual(original, output.read_bytes())
            with self.assertRaisesRegex(ValueError, "different checkpoint"):
                optimize.run(source, output, rounds=1)
            for kind, message in (
                ("width", "Euclidean width"),
                ("stale", "stale channel"),
                ("sign", "different determinant signs"),
            ):
                bad = deepcopy(rec)
                if kind == "width":
                    bad["hi"] += 1
                elif kind == "stale":
                    bad["channel"]["tested_corners"] += 1
                else:
                    bad["rows"][0] = [-x for x in bad["rows"][0]]
                    bad["channel"] = channels.radius(bad["rows"])
                output.write_text(json.dumps(bad))
                with self.assertRaisesRegex(ValueError, message):
                    optimize.run(source, output)

    def test_directional_derivative(self):
        import numpy as np
        import optimize

        rng = np.random.default_rng(17447)
        for m in (3, 5, 7):
            x = rng.normal(size=(2 * m - 1, m))
            active = np.array(
                [np.sort(rng.choice(len(x), m, replace=False)) for _ in range(23)]
            )
            v = rng.normal(size=x.shape)
            s = rng.choice([1, -1], active.shape)
            sig = np.linalg.slogdet(x[active])[0] * rng.choice([1, -1], len(active))
            value, d = optimize.evaluate(x, active, s, sig, True)
            self.assertGreater(float(np.min(abs(value))), 1.0e-5)
            pred = np.sum(d * v[active], axis=(1, 2))
            h = 1.0e-6
            ref = (
                optimize.evaluate(x + h * v, active, s, sig)
                - optimize.evaluate(x - h * v, active, s, sig)
            ) / (2 * h)
            np.testing.assert_allclose(pred, ref, rtol=2.0e-6, atol=2.0e-8)


if __name__ == "__main__":
    unittest.main()
