import unittest

try:
    import numpy as np

    from inverse_physics.certified import pair_interval
    from inverse_physics.eit import (
        Disk,
        PanelTank,
        balanced,
        modal_loss,
        optimal_power,
        pair,
        power_drives,
    )
    from inverse_physics.fem import FiniteTank
    from inverse_physics.fourier import fit_single, multipoles, single_trace
    from inverse_physics.lightcone import MaxwellPorts
    from inverse_physics.waves import (
        ball,
        circle,
        collocation,
        fibonacci_sphere,
        radial_sphere,
    )
except ImportError as exc:
    if exc.name not in ("numpy", "scipy"):
        raise
    np = None


@unittest.skipIf(np is None, "numerical extras unavailable")
class TestSolvers(unittest.TestCase):
    def test_closed_form(self):
        d = Disk(0j, 0.32, 2.0)
        p = 0.5
        q = modal_loss([d], n=4)
        r = [2 * p * 0.32 ** (2 * n) / (n * (1 + p * 0.32 ** (2 * n))) for n in range(1, 5)]
        np.testing.assert_allclose(q, np.diag(np.repeat(r, 2)), atol=2e-15)

    def test_analytic_single(self):
        single = Disk(0.22 - 0.18j, 0.21, -0.62)
        pos, neg = multipoles([single], n=42)
        independent, tail = single_trace(single, n=20)
        self.assertLess(tail, 1.0e-13)
        np.testing.assert_allclose(independent, pos[:20], atol=2e-13)
        self.assertLess(np.linalg.norm(neg), 1e-13)
        self.assertGreater(np.linalg.norm(multipoles(pair(0.08, 0.16, 0.4, 1.2))[1]), 1e-5)
        fit = fit_single(pos, neg)
        self.assertAlmostEqual(fit["radius"], single.radius, places=5)

    def test_conformal_disk(self):
        d = Disk(0.12 - 0.29j, 0.09, 1)
        z = -0.4 + 0.3j
        m = d.mapped(z)
        t = d.center + d.radius * np.exp(2j * np.pi * np.arange(80) / 80)
        np.testing.assert_allclose(abs((t + z) / (1 + z.conjugate() * t) - m.center), m.radius)

    def test_rational_cross_check(self):
        q = modal_loss(pair(0.005, 0.04, 0, 2.0), n=5)
        for sine, weights in [
            (False, {1: 1}),
            (False, {1: 7, 3: 4}),
            (True, {1: 1}),
            (True, {2: 1}),
        ]:
            center, error, _ = pair_interval(weights, ".005", ".04", ".5", order=4, sine=sine)
            vec = np.zeros(10)
            for k, val in weights.items():
                vec[2 * (k - 1) + int(sine)] = val
            self.assertLess(abs(vec @ q @ vec / (vec @ vec) - float(center)), float(error) + 1e-16)

    def test_fem_contact(self):
        d = pair(0.123, 0.184, 0.17, 2.0)
        impedances = np.linspace(0.03, 0.055, 12)
        t = PanelTank(12, contact=impedances)
        f = FiniteTank(12, rings=17, contact=impedances, fitted=d)
        a = t.response() - t.response(d)
        b = f.response() - f.response(d)
        for m in (a, b):
            np.testing.assert_allclose(m @ np.ones(12), 0, atol=1e-11)
            np.testing.assert_allclose(m, m.T, atol=1e-12)
            self.assertGreater(np.linalg.eigvalsh(m).min(), -1.0e-10)
        self.assertLess(np.linalg.norm(a - b) / np.linalg.norm(a), 0.055)
        value, drive = optimal_power(a, b, range(7))
        self.assertAlmostEqual(value, abs(drive @ (a - b) @ drive))
        self.assertTrue(np.all(drive[7:] == 0))
        self.assertAlmostEqual(drive.sum(), 0)
        self.assertLessEqual(value, optimal_power(a, b)[0] + 1e-13)
        drives = power_drives(16)
        np.testing.assert_allclose(drives.sum(0), 0, atol=1.0e-14)
        np.testing.assert_allclose(np.linalg.norm(drives, axis=0), 1)

    def test_domains(self):
        for call in (
            lambda: Disk(0.9, 0.1, -2),
            lambda: pair(0.2, 0.18, 0, 1),
            lambda: PanelTank(contact=0),
            lambda: FiniteTank(contact=-1),
            lambda: optimal_power(np.eye(2), np.eye(2), [0]),
            lambda: ball(-1, 1, [1, 0], circle(12)),
        ):
            with self.assertRaises(ValueError):
                call()

    def test_frequency(self):
        for p, theta in [([0, 1], circle(39)), ([0, 0, 1], fibonacci_sphere(25))]:
            a = 0.6
            k = 3.6
            c = 0.2 * np.array(p)
            f, df = ball(k, a, p, theta, c)
            h = 1e-5
            delta = (ball(k + h, a, p, theta, c)[0] - ball(k - h, a, p, theta, c)[0]) / (2 * h)
            self.assertLess(np.linalg.norm(delta - df) / np.linalg.norm(df), 1e-8)
            self.assertTrue(np.all(np.isfinite(f)))
        u, du = radial_sphere(k, 0.4)
        v, dv = radial_sphere(k, 0.4 + np.pi / k)
        self.assertAlmostEqual(abs(u - v), 0)
        self.assertAlmostEqual(abs(du - dv), np.pi / k**2)

    def test_wave_collocation(self):
        p = [1, 0]
        theta = circle(63)
        f, stats = collocation(3.0, p, theta, circle(92), 0.54 * circle(49), circle(157, 0.19))
        self.assertLess(stats["boundary_max"], 1.0e-6)
        self.assertLess(np.max(abs(f - ball(3.0, 1.0, p, theta)[0])), 1.0e-9)

    def test_port_adapter(self):
        data = {"G": 1j * balanced(3), "L": None}
        out = MaxwellPorts.observe(data, [1, 0, -1], [0, 1, -1])
        self.assertEqual(out, (0.0, 1.0))
        with self.assertRaises(ValueError):
            MaxwellPorts.observe(data, [1, 0, -1])
