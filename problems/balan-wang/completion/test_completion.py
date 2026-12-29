"""End-to-end checks, including corrupted coverage, signs, and resume data."""
from itertools import permutations
from pathlib import Path
import tempfile
import unittest

from audit import audit
from complete import read, save, solve
from optimal import prove, SCALE
from finite import certify
from tilt import prove_tilt
from aim import optimize
from check_aim import verify_aim
from cap import F, decide, verify_direction, verify_multiplier, example
from verify import determinant, verify


BASE = Path(__file__).resolve().parent/'certificates'


def sample():
    return read(BASE/'random4.json.gz')


def problem():
    c = sample()
    return {'fixed': c['fixed'], 'initial': c['initial']}


class CheckTests(unittest.TestCase):
    def reject(self, c):
        for checker in (verify, audit):
            with self.subTest(checker=checker.__module__):
                with self.assertRaises(ValueError):
                    checker(c)

    def test_all(self):
        paths = sorted(BASE.glob('*.json.gz'))
        self.assertEqual(len(paths), 11)
        count = 0
        for file in paths:
            c = read(file)
            v = verify(c)
            self.assertEqual(audit(c), (v['lower'], v['upper'], v['leaves']))
            self.assertLessEqual(v['upper']-v['lower'], 2)
            self.assertGreaterEqual(v['lower'], v['start'])
            count += v['leaves']
        self.assertEqual(count, 624)

    def test_optimal_risk(self):
        p = prove(sample())
        for key, n in [('initial', 70748463673426), ('including', 112407757092214),
                       ('rounded', 64997927331327), ('risk', 64997927331221),
                       ('t', 5871624613218)]:
            self.assertTrue(n*SCALE < p[key].lo*10**14 <= p[key].hi*10**14 < (n+1)*SCALE)

    def test_finite_noise(self):
        lower, upper, margin = certify()
        self.assertEqual(lower, [1, 31, 10830, 299936])
        self.assertEqual(upper, [4, 326, 47912, 0])
        self.assertGreater(margin.lo*1000, 15*SCALE)

    def test_pointing(self):
        lo, hi = example()
        self.assertLess(lo, hi)
        box, radius = prove_tilt()
        self.assertLess(hi, F(radius.lo, SCALE))
        self.assertEqual(len(box), 9)

    def test_cap_includes_fixed_blocks(self):
        from cap import check_all
        a = sample()['fixed']
        self.assertFalse(check_all(a, [5, 0, 4, 5], F(1, 50), F('0.05872'), F(2, 3)))
        self.assertTrue(check_all(a, [5, 0, 4, 5], F(1, 50), F('0.05871'), F(2, 3)))

    def test_rational_cap(self):
        K = [[F(1), F(0)], [F(0), F(-1)]]
        r = F(1, 10)
        p = decide(K, [1, 0], r)
        self.assertIsInstance(p, F)
        verify_multiplier(K, [1, 0], r, p)
        self.assertEqual(decide(K, [0, 1], r), [0, 1])
        with self.assertRaises(ValueError):
            verify_direction(K, [1, 0], r, [0, 1])
        with self.assertRaises(ValueError):
            verify_multiplier(K, [1, 0], r, F(0))

    def test_aim(self):
        c = optimize(problem()['fixed'], F('0.058716246'), F(2, 3), 10**7)
        lo, hi, count = verify_aim(c)
        self.assertGreater(lo, F('0.0339323'))
        self.assertLess(hi, F('0.0339330'))
        self.assertGreater(count, 0)
        end = c['nodes'].pop()
        with self.assertRaises(ValueError):
            verify_aim(c)
        end[0][1:] = [-x for x in end[0][1:]]
        c['nodes'].append(end)
        with self.assertRaises(ValueError):
            verify_aim(c)

    def test_compact(self):
        from compact import compact
        p = sample()
        c = compact(p)
        self.assertEqual(audit(p), audit(c))
        self.assertLess(len(str(c)), len(str(p)))

    def test_incomplete(self):
        c = sample()
        c['proof']['nodes'].pop()
        self.reject(c)

    def test_extra_nodes(self):
        c = sample()
        c['proof']['nodes'].append(c['proof']['nodes'][-1])
        self.reject(c)

    def test_repeated_split(self):
        c = sample()
        c['proof']['nodes'][0] = c['proof']['root']
        self.reject(c)

    def test_wrong_side(self):
        c = sample()
        test = c['proof']['nodes'][-1][0]
        test[1:] = [-v for v in test[1:]]
        self.reject(c)

    def test_cancellation(self):
        c = sample()
        leaf = c['proof']['nodes'][-1]
        leaf[:] = leaf[:1]
        self.reject(c)

    def test_vector_types(self):
        for value in (True, 0., None):
            c = sample()
            c['proof']['nodes'][-1][0][1] = value
            self.reject(c)

    def test_wrong_scores(self):
        for name in ('old', 'before', 'after'):
            for delta in (-1, 1):
                c = sample()
                c[name]['lo'] += delta
                self.reject(c)

    def test_fixed_shortcut_inapplicable(self):
        c = sample()
        c['proof'] = {'kind': 'fixed'}
        self.reject(c)

    def test_cap(self):
        c = solve(dict(fixed=[[1, 0], [1, 0]], initial=[0, 1]), goal='including')
        self.assertIn('cap', c['proof'])
        self.assertEqual(audit(c), (10**7-1, 10**7+1, 0))
        c['upper'] = 10**7-1
        self.reject(c)

    def test_fixed_zero(self):
        c = solve(dict(fixed=[[1, 0], [1, 0]], initial=[0, 1]))
        self.assertEqual(c['proof'], {'kind': 'fixed'})
        self.assertEqual(audit(c), (0, 1, 0))
        self.assertEqual(verify(c)['lower'], 0)

    def test_replacement(self):
        c = solve(problem(), 10**7)
        self.assertEqual(c['proof'], {'kind': 'fixed'})
        self.assertEqual(audit(c), (587162, 587163, 0))
        self.assertLess(3*verify(c)['start'], verify(c)['lower'])

    def test_resume(self):
        with tempfile.TemporaryDirectory() as root:
            p = Path(root)/'resume.json'
            for budget in (4, 5):
                with self.assertRaises(InterruptedError):
                    solve(problem(), 10**6, 'including', p, budget)
            self.assertEqual(len(read(p)['nodes']), 9)
            with self.assertRaisesRegex(ValueError, 'checkpoint'):
                solve(problem(), 10**7, 'including', p)
            c = solve(problem(), 10**6, 'including', p)
            self.assertEqual(audit(c)[:2], (112879, 112881))
            out = Path(root)/'saved.json.gz'
            save(out, c)
            self.assertEqual(c, read(out))

    def test_invalid_resume_leaf(self):
        with tempfile.TemporaryDirectory() as root:
            p = Path(root)/'resume.json'
            with self.assertRaises(InterruptedError):
                solve(problem(), 10**6, 'including', p, 4)
            bad = read(p)
            bad['nodes'] = [[]]
            save(p, bad)
            with self.assertRaises(ValueError):
                solve(problem(), 10**6, 'including', p)

    def test_zero_direction(self):
        c = sample()
        c['fixed'][2] = [0]*4
        self.reject(c)

    def test_unassigned(self):
        c = sample()
        first = next(k for k, x in enumerate(c['proof']['nodes']) if type(x) is list)
        assigned = c['proof']['nodes'][:first]+[c['proof']['root']]
        test = c['proof']['nodes'][first][0]
        test[0] = next(k for k in range(20) if k not in assigned)
        self.reject(c)

    def test_exact_pivots(self):
        for n in range(1, 6):
            for p in permutations(range(n)):
                a = [[int(j == p[i])*(i+1) for j in range(n)] for i in range(n)]
                sign = (-1)**sum(p[i] > p[j] for i in range(n) for j in range(i+1, n))
                self.assertEqual(determinant(a), sign*[1, 1, 2, 6, 24, 120][n])


if __name__ == '__main__':
    unittest.main()
