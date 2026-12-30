"""Test the illustrated layouts, table and public reader for four-trials.tex."""
import re
import unittest
from pathlib import Path

from audit_profile_tall import geometry, layers, malformed
from profile_tall import Grid, Plan, Strip, bounds, classify, verify


class Reader(unittest.TestCase):
    def test_replay(self):
        malformed()
        # Height 23 has one unit to spare. Doubling all lengths leaves
        # the count and every indexed placement unchanged up to scale.
        n, original = bounds(88, 23, 5, 7)
        self.assertEqual(n, 55)
        for k in (1, 2, 13, 2**400+5):
            dims = (88*k, 23*k, 7*k, 5*k)
            plan = classify(*dims, n)
            self.assertTrue(verify(*dims, n, plan))
            self.assertIsNone(classify(*dims, n+1))
            for i in range(n):
                self.assertEqual(plan.tile(i), tuple(k*x for x in original.tile(i)))

    def test_endpoints(self):
        # Empty residue, no tiles, f=1, a=Lu, and a<Lu.
        cases = [(5, 22, 5, 7, 3), (4, 22, 5, 7, 0),
                 (24, 12, 5, 7, 8), (26, 18, 4, 6, 19),
                 (28, 24, 5, 8, 16)]
        for W, H, a, b, optimum in cases:
            n, plan = bounds(W, H, a, b)
            self.assertEqual(n, optimum)
            self.assertIsNone(classify(W, H, a, b, n+1))
            geometry(plan, True)
            if n:
                self.assertTrue(verify(W, H, b, a, n, plan))
        self.assertEqual(bounds(3, 15, 3, 5), (None, None))
        with self.assertRaises(ValueError):
            classify(3, 15, 3, 5, 1)


class Article(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.source = Path(__file__).with_name("four-trials.tex").read_text()
        cls.figures = re.findall(r"\\begin\{figure\}(.*?)\\end\{figure\}", cls.source, re.S)
        if len(cls.figures) != 4:
            raise AssertionError("expected the four native figures")

    def _layout(self, text, plan):
        raw = re.findall(r"\\tilegrid" + r"\{(\d+)\}"*6, text)
        shown = []
        for values in raw:
            x, y, w, h, c, r = map(int, values)
            shown.append(Grid(x, y, c, r, w, h))
        expected = [plan.vertical_grid()] if plan.pure else []
        for i in range(plan.strip.m):
            expected.extend(plan.row(i))
        self.assertEqual(shown, expected)
        geometry(plan, True)
        s = plan.strip
        self.assertIn(f"rectangle ({s.W},{s.H});", text)
        free = {(x, y) for x in range(s.W) for y in range(s.H)}
        for grid in shown:
            for k in range(grid.count):
                X, Y, w, h = grid.tile(k)
                for x in range(X, X+w):
                    for y in range(Y, Y+h):
                        free.remove((x, y))
        return free

    def test_figures_1_and_2(self):
        free = self._layout(self.figures[0], classify(88, 22, 5, 7, 55))
        self.assertEqual(len(free), 11)
        panels = self.figures[1].split(r"\begin{scope}")
        self.assertEqual(len(panels), 3)
        first = Plan(Strip(5, 2, 1, 24), 0, ((1, 2),))
        second = Plan(Strip(5, 2, 2, 17), 0, ((1, 2),))
        self.assertEqual(self._layout(panels[1], first),
                         {(x, y) for x in range(10, 14) for y in range(5, 7)})
        self.assertEqual(self._layout(panels[2], second),
                         {(x, y) for x in range(7, 10) for y in range(7, 10)})

    def test_figure_3(self):
        f = 5
        bands = [range((f-1)*i, (f-1)*i+f) for i in range(f+1)]
        sample = list(range(3, f*f, f))
        groups = {y: [i for i, band in enumerate(bands) if y in band] for y in sample}
        figure = self.figures[2]
        self.assertIn(r"(\i,{4*\i}) rectangle +(.78,5)", figure)
        self.assertIn("{"+",".join(map(str, sample))+"}", figure)
        singles = ",".join(f"{y}/{g[0]}" for y, g in groups.items() if len(g) == 1)
        self.assertIn("{"+singles+"}", figure)
        self.assertEqual([(y, g) for y, g in groups.items() if len(g)>1], [(8, [1, 2])])
        self.assertIn(r"(3,8.5){\(\{1,2\}\)}", figure)

    def test_figure_4(self):
        figure = self.figures[3]
        data = re.findall(r"([\d.]+)/(\d+)/(\d+)/(\d+)/(?:sea|gold)", figure)
        self.assertEqual(len(data), 4)
        for m in (6, 7):
            used = []
            for y, last, first, stop in data:
                if int(last) != m-1:
                    continue
                pairs = list(range(int(first), int(stop)+1, 2))
                used.extend(pairs)
                self.assertIn(f"(6.6,{y}) {{{m-len(pairs)} groups}}", figure)
            self.assertEqual(sorted(used), list(range(m-1)))

    def test_four_trials_table(self):
        section = self.source.split(r"\label{sec:examples}")[1]
        table = section.split(r"\midrule", 1)[1].split(r"\bottomrule", 1)[0]
        rows = [line.strip()[:-2] for line in table.splitlines() if line.strip()]
        self.assertEqual(len(rows), 4)
        for index, row in enumerate(rows):
            fields = row.split("&")
            a, b, W, H, d, G, n = map(int, fields[:7])
            opt, plan = bounds(W, H, a, b)
            geometry(plan, True)
            s = plan.strip
            self.assertEqual((d, G, n), (s.d, opt-s.m*s.M, opt))
            raw = (0, d, d+1, s.f-G+1)
            counts = []
            for j in raw:
                if not 0 <= j*a <= W:
                    counts.append(None)
                    continue
                budget, z = divmod(W-j*a, b)
                counts.append(s.f*j+s.m*budget+layers(a, s.u, z, s.m, budget))
            expected = ["--" if k is None else (r"\textbf{"+str(n)+"}" if k == n else str(k))
                        for k in counts]
            self.assertEqual(fields[7:], expected)
            self.assertEqual([i for i, k in enumerate(counts) if k == n], [index])
            self.assertEqual(W//a-s.M, (2, 5, 2, 2)[index])
            print((W, H, a, b, n), "pure columns", raw, "totals", counts)


if __name__ == "__main__":
    unittest.main(verbosity=2)
