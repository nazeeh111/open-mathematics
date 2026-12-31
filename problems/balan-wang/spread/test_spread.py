"""Small, exhaustive reference checks of the search and the certificate interfaces."""
import contextlib
import copy
from fractions import Fraction
from io import StringIO
from itertools import combinations, product
import json
from math import comb, factorial, prod
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

import audit
import core
import large
import population
import storage
import proof
import separate as search


def powers(n, m):
    return [[1 if k == 0 else i**k for k in range(m)] for i in range(n)]


A = [[1, 1, -1], [1, 3, 5], [3, -5, 2], [-4, 1, 2], [1, 2, 3]]


def all_masses(a, w):
    return {b: proof.determinant([a[j] for j in b])**2 * prod(w[j] for j in b)
            for b in combinations(range(len(a)), len(a[0]))}


class ExactSearch(unittest.TestCase):

    def test_volume_law(self):
        for a in (A, powers(6, 4), powers(7, 3)):
            m = len(a[0])
            w = search.scales(a, 'unit')
            terms = all_masses(a, w)
            divisor = search.content(w, m)
            start = search.root(a, w)
            for take1, take2 in product((0, 1), repeat=2):
                node = start.child(1, take1).child(0, take2)
                masses = {b: v for b, v in terms.items()
                          if (1 in b) == take1 and (0 in b) == take2}
                self.assertEqual(node.mass*divisor, sum(masses.values()))
                for i, j in enumerate(node.labels):
                    self.assertEqual(node.mat[i][i]*divisor,
                                     sum(v for b, v in masses.items() if j in b))
                    for k, l in enumerate(node.labels):
                        if i != k:
                            pair = sum(v for b, v in masses.items() if j in b and l in b)
                            self.assertEqual(pair*node.mass,
                                divisor*(node.mat[i][i]*node.mat[k][k]
                                         - node.mat[i][k]*node.mat[k][i]))

    def test_rounded_terms(self):
        node = search.root(A, search.scales(A, 'unit'))
        u, v = node.terms(3, 10**5)
        n = len(A)
        p = Fraction(node.h, n)
        kernel = [[Fraction(t, node.mass) for t in r] for r in node.mat]
        first = second = Fraction()
        for i in range(n):
            x = 3*abs(kernel[i][i]-p)
            first += x*x/2 if x < 1 else x-Fraction(1, 2)
            for j in range(i):
                y = (n-1)*kernel[i][j]*kernel[j][i]/(p*(1-p))
                second += ((1-y)/(1+y))**2
        self.assertLess(abs(first/n*10**5-u), 1)
        self.assertLess(abs(second/comb(n, 2)*10**5-v), 1)

    def test_interpolation(self):
        for h in range(10):
            for k, w in enumerate(search.interpolation(h)):
                for j in range(h+1):
                    self.assertEqual(sum(c*t**j for t,c in enumerate(w, 1)),
                                     factorial(h)*int(k == j))

    def test_layers_and_rounding(self):
        for a, mode in product((A, powers(7, 4), large.source(4)['rows']), ('unit', 'raw')):
            w = search.scales(a, mode)
            high, low, path, pos, (hi, lo), groups = search.separate(a, w)
            masses = all_masses(a, w)
            div = search.content(w, len(a[0]))
            for k, mean in groups.items():
                values = [v for b, v in masses.items()
                          if all((i in b) == take for i, take in path)
                          and len(set(b).intersection(pos)) == k]
                self.assertEqual(sum(values), div*len(values)*mean)
            self.assertGreaterEqual(masses[tuple(high)], groups[hi]*div)
            self.assertLessEqual(masses[tuple(low)], groups[lo]*div)

    def test_swaps(self):
        w = search.scales(A, 'unit')
        masses = all_masses(A, w)
        for b, val in masses.items():
            ratios = [Fraction(v, val) for c, v in masses.items() if len(set(b)-set(c)) == 1]
            edges = search.neighbors(A, w, list(b))
            self.assertEqual([z[0] for z in edges], [min(ratios), max(ratios)])

    def test_signals(self):
        for a, mode in product((A, powers(3, 2), powers(8, 3)), ('unit', 'raw')):
            src = {'rows':a}
            rec = search.solve(a, mode)
            result = proof.verify(src, rec, mode)
            self.assertGreater(result['omega_upper'], 0)
            self.assertEqual('partner' in rec, len(a) == 2*len(a[0])-1)

    def test_corruption(self):
        src = {'rows': A}
        rec = search.solve(A)
        for field, bad in [('block',[0, 1, 1]), ('test',['0x0']*3), ('partner',rec['test']),
                           ('exchange',[[0,1,2],[2,3,4]]), ('rounded',[[0,True,2],[0,1,2]]),
                           ('format','bad'), ('extra',None), ('scale','raw')]:
            with self.subTest(field=field), self.assertRaises(ValueError):
                proof.verify(src, dict(rec, **{field:bad}))
        with self.assertRaises(ValueError):
            proof.verify({'rows':A[::-1]}, rec)

    def test_singular_input(self):
        for data in ({}, {'rows':[[0,0]]*3}, {'rows':[[1,2.0]]*3}):
            with self.assertRaises(ValueError):
                search.input_rows(data)
        with self.assertRaises(ValueError):
            search.solve([[1, 1]]*3)


class Angular(unittest.TestCase):
    def test_direct_recomputation(self):
        for a, mode in product((A, powers(3, 2), large.source(4)['rows']), ('unit', 'raw')):
            n, m = len(a), len(a[0])
            for h in combinations(range(n), m-2):
                vals = list(core.trials(a, h, mode))
                self.assertEqual(len(vals), 2*(m+1))
                for score, ids, _, u in vals:
                    g = [proof.norm2(row) for row in a]
                    if mode == 'raw':
                        g = [max(g)]*n
                    det, columns = audit.eliminate([a[j] for j in ids], inverse=True)
                    value = Fraction(det**2*proof.norm2(u),
                              sum(g[k]*audit.scalar(u, col)**2 for k, col in zip(ids, columns)))
                    self.assertEqual(value, score)
                rec = core.solve(a, h, mode)
                data = proof.verify({'rows':a}, rec, mode)
                self.assertEqual(data['probe'], min(t[0] for t in vals))

    def test_bad_probe(self):
        rec = core.solve(A, (1,))
        for key, bad in [('core',[1,1]), ('probe',['0x1','0x0','0x0']),
                         ('test',['0x0']*3), ('partner',rec['test'])]:
            with self.subTest(key=key), self.assertRaises(ValueError):
                proof.verify({'rows':A}, dict(rec, **{key:bad}))
        # For a Vandermonde array the middle direction separates 0 and 2.
        a = powers(5, 3)
        valid = core.solve(a, (4,))
        with self.assertRaisesRegex(ValueError, 'cyclic neighbor'):
            proof.verify({'rows':a}, dict(valid, block=[0,2,4]))

    def test_resume(self):
        with tempfile.TemporaryDirectory() as tmp:
            source = Path(tmp)/'rows.json'
            source.write_text(json.dumps({'rows':A}))
            out = Path(tmp)/'trial'
            def run(seed, count):
                argv = ['core.py',str(source),str(out),'--seed',str(seed),'--count',str(count)]
                with patch.object(sys,'argv',argv), contextlib.redirect_stdout(StringIO()):
                    core.main()
            run(20, 1)
            first = out/'trial-000000.json'
            previous = first.read_bytes()
            run(20, 3)
            self.assertEqual(previous, first.read_bytes())
            with self.assertRaises(ValueError):
                run(21, 2)
            bad = copy.deepcopy(json.loads(previous))
            bad['probe'][0] = '0x3'
            first.write_text(json.dumps(bad))
            with self.assertRaises(ValueError):
                run(20, 1)

    def test_threshold(self):
        a = [[1, 0], [0, 2], [1, 1]]
        g = [[search.dot(x, y) for y in a] for x in a]
        self.assertTrue(population.above(g, (0,1), population.D-1))
        self.assertFalse(population.above(g, (0,1), population.D))
        self.assertFalse(population.above(g, (0,1), population.D+1))

    def test_stale_but_valid_trial(self):
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp)
            start = large.trial(2, 0, folder)
            target = folder/f'power-2-{large.SEED}-0.json'
            record = json.loads(target.read_text())
            record['test'] = ['0xc', '-0x5']
            changed = proof.verify(large.source(2), record)['ray']
            self.assertNotEqual(start, changed)
            target.write_text(json.dumps(record))
            with self.assertRaisesRegex(ValueError, 'run mismatch'):
                large.trial(2, 0, folder)

    def test_interrupted_settings(self):
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp)
            src = base/'a.json'
            src.write_text(json.dumps({'rows':A}))
            out = base/'out'
            out.mkdir()
            partial = out/'.part-a71rk82y'
            partial.write_text('{"seed":')
            self.assertTrue(storage.uncommitted(partial))
            with patch.object(sys, 'argv', ['core.py',str(src),str(out),'--seed','8']), \
                    contextlib.redirect_stdout(StringIO()):
                core.main()
            self.assertEqual(partial.read_text(), '{"seed":')
            self.assertTrue((out/'settings.json').is_file())
            self.assertTrue((out/'trial-000000.json').is_file())
            other = base/'other'
            other.mkdir()
            (other/'.part-journal.txt').write_text('existing data')
            with patch.object(sys, 'argv', ['core.py',str(src),str(other)]), \
                    self.assertRaisesRegex(ValueError, 'other files'):
                core.main()
            self.assertFalse((other/'settings.json').exists())

    def test_long_decimal(self):
        scale = 10**2200
        a = [[z*scale for z in row] for row in A[:2]]+A[2:]
        rec = search.solve(a, mode='raw')
        vals = proof.verify({'rows':a}, rec, expected='raw')
        self.assertEqual(vals['extremes'], Fraction(58*scale**2, 91)**2)
        value = proof.endpoint(vals['extremes'], 9, False)
        self.assertEqual(len(value.split('.')[0]), 4400)
        whole = value.replace('.','')
        n = 0
        for ch in whole:
            n = n*10+int(ch)
        self.assertEqual(n, 10**9*58*scale**2//91)

    def test_publish_once(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp)/'test'
            storage.publish(path, 'first')
            with self.assertRaises(FileExistsError):
                storage.publish(path, 'second')
            self.assertEqual(path.read_text(), 'first')
            self.assertEqual(list(path.parent.iterdir()), [path])

    def test_stress_generator(self):
        for m in (2,3,4):
            a = large.source(m)['rows']
            for labels in combinations(range(2*m-1), m):
                expected = prod(j-i for i,j in combinations(labels,2))
                det = proof.determinant([a[i] for i in labels])
                self.assertEqual((det-expected) % large.PRIME, 0)


if __name__ == '__main__':
    unittest.main()
