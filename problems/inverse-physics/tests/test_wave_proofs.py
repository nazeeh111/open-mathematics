"""End-to-end examples using only rational samples and the public command line."""

import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def verify(name, *extra):
    call = subprocess.run(
        [sys.executable, "-B", str(ROOT / "proofs" / (name + ".py")), *map(str, extra)],
        cwd=ROOT,
        capture_output=True,
        text=True,
        check=True,
    )
    return json.loads(call.stdout)


class TestProofs(unittest.TestCase):
    def test_saved(self):
        for name in ("ball", "barrier", "noisy_wave", "mask", "separation"):
            self.assertEqual(
                verify(name), json.loads((ROOT / "proofs" / (name + ".json")).read_text())
            )

    def test_single_wave_plan(self):
        original = json.loads((ROOT / "benchmarks/noisy_wave.json").read_text())
        with tempfile.TemporaryDirectory() as td:
            path = Path(td) / "stage.json"
            for n in (8, 16, 32):
                doc = {**original, "receivers": n, "samples": original["samples"][:: 32 // n]}
                path.write_text(json.dumps(doc))
                outcome = verify("noisy_wave", "--input", path)
                self.assertEqual(outcome["action"], "stop" if n == 32 else "double receiver count")
                self.assertTrue(outcome["steps"][-1]["witness"])
            self.assertEqual(
                verify("noisy_wave", "--input", path, "--target", "1/1000")["action"],
                "accuracy not certified",
            )
            doc["samples"][1][0] += 10
            path.write_text(json.dumps(doc))
            outcome = verify("noisy_wave", "--input", path)
            self.assertFalse(outcome["steps"][-1]["witness"])
            self.assertFalse(outcome["steps"][-1]["certified"])

    def test_no_optimized_verifier(self):
        for name in ("ball", "barrier", "equator", "noisy_wave", "mask", "separation"):
            call = subprocess.run(
                [sys.executable, "-B", "-O", str(ROOT / "proofs" / (name + ".py"))],
                cwd=ROOT,
                capture_output=True,
                text=True,
            )
            self.assertNotEqual(call.returncode, 0)

    def test_optimized_import(self):
        bad = """
from pathlib import Path
import json,sys
sys.path.insert(0,'proofs')
from noisy_wave import certify
doc=json.loads(Path('benchmarks/noisy_wave.json').read_text())
doc['first_eight_trial']['numerators'][0]*=2
print(certify(doc))
"""
        for option in ([], ["-O"]):
            result = subprocess.run(
                [sys.executable, "-B", *option, "-c", bad], cwd=ROOT, text=True, capture_output=True
            )
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("RuntimeError" if option else "AssertionError", result.stderr)
            self.assertNotIn("stop", result.stdout)
