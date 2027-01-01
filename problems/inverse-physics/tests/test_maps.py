"""Independent angular pattern and derivative checks for the fitted maps."""

import json
import unittest
from pathlib import Path

import numpy as np

from benchmarks.impostor import analytic
from benchmarks.maps import acquire
from inverse_physics.maps import budget, fit, guarded_fit, propose, source_model, wall

ROOT = Path(__file__).resolve().parents[1]


class TestMaps(unittest.TestCase):
    def setUp(self):
        self.theta = 2 * np.pi * np.arange(19) / 19
        self.k = 2.7
        self.inc = 0.29
        self.settings = dict(k=self.k, incident=self.inc, cfie_grids=(64, 128))

    def test_derivative(self):
        # Validate against finite differences of a boundary-integral solve.
        v = np.array([0.03, -0.02, 0.75, 0.027, 0.015, 0.008, -0.002])
        delta = np.array([0.4, -0.1, -0.2, -0.35, 0.25, 0.1, -0.12])
        predicted, J, trace = source_model(self.k, self.inc, self.theta, v, order=88)
        truth, info = acquire(self.settings, v, self.theta)
        self.assertLess(info["refinement"], 2e-10)
        self.assertLess(trace, 1e-6)
        np.testing.assert_allclose(predicted, truth, rtol=0, atol=2e-7)
        h = 1.0e-5
        plus, minus = [acquire(self.settings, v + a * h * delta, self.theta)[0] for a in (1, -1)]
        np.testing.assert_allclose((plus - minus) / (2 * h), J @ delta, rtol=0, atol=4e-6)

    def test_disk_and_translation(self):
        v = [0.11, -0.06, 0.74]
        expected = analytic(self.k, self.inc, self.theta, v[2])
        q = np.exp(1j * self.inc) - np.exp(1j * self.theta)
        phase = np.exp(1j * self.k * (q.conj() * complex(*v[:2])).real)
        got, J, _ = source_model(self.k, self.inc, self.theta, v, order=76)
        np.testing.assert_allclose(got, expected * phase, rtol=0, atol=1.0e-7)
        shift = 1j * self.k * expected * phase
        np.testing.assert_allclose(
            J[:, :2], np.c_[shift * q.real, shift * q.imag], rtol=0, atol=1e-6
        )
        est, history = fit(self.k, self.inc, self.theta, expected * phase, degree=0, order=48)
        np.testing.assert_allclose(est, v, atol=1e-6)
        self.assertLess(history[-1]["residual"], 1e-6)

    def test_design_from_normal_equations(self):
        v = [0.02, 0.07, 0.81, 0.05, 0.01]
        ids = [2, 6, 7, 9]
        res = propose(self.k, self.inc, self.theta, v, ids, order=46, damping=0.03)
        pred, J, _ = source_model(self.k, self.inc, self.theta, v, order=46)
        np.testing.assert_allclose(pred, res["predicted"])
        for i, val in res["scores"].items():
            self.assertNotIn(i, ids)
            m = J[ids + [i]]
            B = np.vstack([m.real, m.imag, 0.03 * np.eye(len(v))])
            sig = np.linalg.svd(B, compute_uv=False)
            self.assertAlmostEqual(val, float(np.sum(sig**-2)), places=7)
        self.assertEqual(res["scores"][res["index"]], min(res["scores"].values()))

    def test_replay_new_failure(self):
        # The guard sees just the eleven measured rows on this new trial.
        doc = json.loads((ROOT / "benchmarks/restart.json").read_text())
        case = doc["validation"][5]
        s = json.loads((ROOT / "benchmarks/map_protocol.json").read_text())
        angles = 2 * np.pi * np.arange(s["full_grid"]) / s["full_grid"]
        measured = angles[:: s["available_stride"]][s["initial"]]
        z = np.array(case["data"])
        v, path, audit = guarded_fit(
            s["k"],
            s["incident"],
            measured,
            z[:, 0] + 1j * z[:, 1],
            order=s["mfs_order"],
            noise=s["noise_modulus"],
            steps=s["max_iterations"],
            trigger=doc["settings"]["trigger"],
            trust=doc["settings"]["trust"],
        )
        self.assertLess(path[-1]["residual"], 0.002)
        self.assertLessEqual(path[-1]["residual"], audit["base"][-1]["residual"])
        self.assertLess(max(abs(wall(v, 2048)[0] - wall(case["truth"], 2048)[0])), 0.01)
        self.assertLessEqual(budget(v), s["budget"])
        if audit["restart"] is not None:
            for a, b in zip(audit["restart"], audit["restart"][1:]):
                step = np.subtract(a["parameters"], b["parameters"])
                self.assertLessEqual(np.linalg.norm(step), doc["settings"]["trust"] + 1e-13)
        else:
            self.assertEqual(audit["chosen"], "base")

    def test_rejections(self):
        v = [0, 0, 0.75]
        y = np.ones(19)
        args = (self.k, self.inc, self.theta)
        with self.assertRaises(ValueError):
            fit(*args, y, initial=v)
        with self.assertRaises(ValueError):
            fit(*args, y, degree=0, trust=-0.1)
        with self.assertRaises(ValueError):
            fit(*args, y, degree=1, initial=v + [0.8, 0])
        with self.assertRaises(ValueError):
            source_model(*args, v + [0.54, 0])
        with self.assertRaises(ValueError):
            guarded_fit(*args, y, trigger=-1, trust=0.1)
        with self.assertRaises(ValueError):
            propose(*args, v, [0, 0])
        with self.assertRaises(ValueError):
            propose(*args, v, list(range(len(self.theta))))
        with self.assertRaises(ValueError):
            wall(v, 2)
        with self.assertRaises(ValueError):
            budget(v + [0])


if __name__ == "__main__":
    unittest.main()
