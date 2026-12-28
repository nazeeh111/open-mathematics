"""Regression checks for the visible example and its exact source data."""
import csv
from fractions import Fraction as Q
import json
from pathlib import Path
import unittest

from blocks import check_plot, decimal_pair, records


class Plot(unittest.TestCase):
    def test_figure(self):
        path = Path(__file__).resolve().parent
        frame = json.loads((path.parent / "certificates/frames/m4.json").read_bytes())
        data = records(frame, plot=True)
        with (path / "spectra.csv").open(newline="") as f:
            self.assertEqual(data, list(csv.DictReader(f)))
        self.assertEqual(len(data), 35)
        self.assertEqual(max(data, key=lambda r: Q(r["tail"]))["rows"], "2 3 4 6")
        for row in data:
            # Rounded sum of squares equals four to within rounding error.
            ss = [Q(row["s" + str(i)]) for i in range(1, 5)]
            self.assertEqual(sorted(ss), ss)
            self.assertLess(abs(sum(x*x for x in ss)-4), Q(1, 100000))
        src = path.parent / "gain.tex"
        if not src.is_file():
            src = path.parents[1] / "gain.tex"
        text = src.read_text(encoding="utf-8")
        check_plot(data, text)
        with self.assertRaises(ValueError):
            check_plot(data[::-1], text)
        with self.assertRaises(ValueError):
            records(frame, bits=4, plot=True)

    def test_rounding(self):
        self.assertEqual(decimal_pair(Q(1, 2), Q(1, 2), 5, root=True), "0.70711")
        self.assertEqual(decimal_pair(Q(1, 20), Q(1, 20), 1), "0.1")
        with self.assertRaises(ValueError):
            decimal_pair(Q(1, 20), Q(1, 5), 2)
        with self.assertRaises(ValueError):
            decimal_pair(Q(1, 20), Q(1, 10), 1, root=True)
