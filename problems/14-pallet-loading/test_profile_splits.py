"""Fast reader-facing certificate examples, run with python3 -B -m unittest."""
import json
from pathlib import Path
import subprocess
import sys
import unittest

from profile_splits import Grid, optimum, prescribed, sampled, verify


class ProfileSplits(unittest.TestCase):
    def assert_layout(self, board, counts, limit=7):
        plan = prescribed(*board, *counts)
        self.assertIsNotNone(plan)
        self.assertLessEqual(len(plan), limit)
        self.assertTrue(verify(*board, *counts, plan))
        return plan

    def test_opening_figure(self):
        board = 43, 59, 7, 10
        face = optimum(*board)
        self.assertEqual(face.total, 34)
        self.assertEqual([face.at(i) for i in range(face.size)], [4, 10, 16, 22, 28])
        for k in range(35):
            boxes = face.grids(k)
            if k in (4, 10, 16, 22, 28):
                self.assertLessEqual(len(boxes), 4)
                self.assertTrue(verify(*board, k, 34-k, boxes))
            else:
                self.assertIsNone(boxes)
        self.assertEqual(face.grids(10), (
            (0, 0, 10, 7, 2, 1), (0, 7, 7, 10, 3, 5),
            (21, 0, 10, 7, 2, 4), (21, 28, 7, 10, 3, 3)))

    def test_layer_choice(self):
        self.assert_layout((16, 20, 4, 5), (10, 4))
        self.assert_layout((16, 9, 4, 5), (3, 4))
        self.assertIsNone(prescribed(16, 9, 4, 5, 4, 4))

    def test_shortened_strip(self):
        self.assert_layout((28, 21, 4, 7), (5, 14), 7)
        self.assertIsNone(prescribed(28, 21, 4, 7, 6, 14))
        self.assert_layout((15, 21, 3, 5), (4, 13), 7)

    def test_false_splits(self):
        for t in (1, 5, 2**220+1):
            board = 9, 12*t, 3, 4
            for u in (0, t//2, t-1):
                for j in (3, 4):
                    l = 9*u+j
                    k = 8*t+u-l
                    self.assertTrue(sampled(*board, k, l))
                    self.assertIsNone(prescribed(*board, k, l))
                    self.assert_layout(board, (k-1, l))
            self.assert_layout(board, (0, 9*t), 4)

    def test_divisible(self):
        self.assert_layout((16, 19, 2, 4), (9, 13), 7)
        self.assertEqual(self.assert_layout((16, 19, 2, 4), (0, 0)), ())
        self.assert_layout((9, 77, 3, 7), (2, 25), 7)
        self.assertIsNone(prescribed(9, 77, 3, 7, 3, 28))

    def test_divisible_counts(self):
        self.assert_layout((43, 59, 7, 10), (8, 24), 6)
        self.assert_layout((43, 59, 7, 10), (0, 0), 6)

    def test_unknown_is_distinct_from_no(self):
        with self.assertRaises(NotImplementedError):
            prescribed(43, 59, 7, 10, 11, 21)
        with self.assertRaises(ValueError):
            optimum(5, 12, 2, 3)
        with self.assertRaises(ValueError):
            prescribed(9, 12, 3, 4, True, 3)
        with self.assertRaises(IndexError):
            optimum(9, 12, 3, 4).at(-1)

    def test_decimal_interface(self):
        script = Path(__file__).with_name("profile_splits.py")
        for digits in (2200, 5000):
            wall = "2"+"0"*digits
            result = subprocess.run([sys.executable, "-B", str(script), wall, wall, "1", "2"],
                                    capture_output=True, check=True, text=True)
            record = json.loads(result.stdout, parse_int=str)
            self.assertEqual(record["optimum"], "2"+"0"*(2*digits))
            self.assertTrue(record["fits"])
        other = script.with_name("profile_fifteen.py")
        result = subprocess.run([sys.executable, "-B", str(other), "1"+"0"*5000,
                                 "0", "0", "--enlarge", "4"+"0"*5000],
                                capture_output=True, check=True, text=True)
        self.assertTrue(json.loads(result.stdout, parse_int=str)["fits"])

    def test_staircase(self):
        from profile_staircase import grid_at, instance, plan, verify_runs
        for d, g, q, e in ((3, 2, 1, 1), (11, 9, 5, 3), (2**240, 2, 1, 1)):
            board = instance(d, g, q, e)
            runs = plan(d, g, q, e)
            self.assertTrue(verify_runs(*board, runs))
            self.assertEqual(sum(r.times for r in runs), 3*d+2)
            with self.assertRaises(IndexError):
                grid_at(board[3], runs, 3*d+2)
            damaged = list(runs)
            damaged[1] = damaged[1]._replace(x=0)
            self.assertFalse(verify_runs(*board, damaged))
        with self.assertRaises(ValueError):
            instance(3, 3, 2, 2)
        script = Path(__file__).with_name("profile_staircase.py")
        n = "1"+"0"*1500
        result = subprocess.run([sys.executable, "-B", str(script), n, n, "1"],
                                capture_output=True, check=True, text=True)
        data = json.loads(result.stdout, parse_int=str)
        self.assertEqual(data["minimum_grids"], "3"+"0"*1499+"2")
        self.assertGreater(len(data["board"][0]), 5900)

    def test_frontier(self):
        import profile_staircase as st
        script = Path(__file__).with_name("profile_staircase.py")
        for d, g, l, answer in ((3, 2, 12, 9), (3, 2, 13, 7), (3, 2, 19, -1), (3, 3, 24, 8)):
            result = subprocess.run([sys.executable, "-B", str(script), str(d), str(g),
                                     "--vertical", str(l)],
                                    capture_output=True, check=True, text=True)
            record = json.loads(result.stdout)
            self.assertEqual(record["maximum"], answer)
            self.assertEqual(record["fits"], answer >= 0)
            if answer >= 0:
                self.assertTrue(st.verify_runs(*record["board"], *record["tile"],
                                               answer, l, record["runs"]))
        self.assertIsNone(st.plan(3, 2, 0))

    def test_four(self):
        from profile_four import layout
        plan = layout(2, 9, 12)
        self.assertTrue(verify(30, 26, 5, 7, 9, 12, plan))
        self.assertEqual(len(plan), 11)
        self.assertIsNone(layout(2, 9, 12, guillotine=True))
        self.assertIsNone(layout(2, 8, 13))

    def test_seven_grid_limit(self):
        for board, counts in (((152, 2927, 8, 50), (49, 974)),
                              ((770, 13640, 22, 154), (59, 1333)),
                              ((1302, 2785, 62, 118), (55, 327))):
            self.assert_layout(board, counts)

    def test_malformed(self):
        board = 9, 12, 3, 4
        good = Grid(0, 0, 3, 4, 3, 1)
        self.assertTrue(verify(*board, 0, 6, [good, good._replace(y=4)]))
        self.assertFalse(verify(*board, 0, 6, [good, good]))
        self.assertFalse(verify(*board, 0, 3, [good._replace(x=1)]))
        self.assertFalse(verify(*board, 3, 0, [good]))
        self.assertFalse(verify(*board, 0, 3, [good._replace(rows=True)]))
        self.assertFalse(verify(*board, 0, 3, [good._replace(height=0)]))
        self.assertFalse(verify(*board, 0, 3, [tuple(good)[:-1]]))


if __name__ == "__main__":
    unittest.main()
