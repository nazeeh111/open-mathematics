"""Tests of the certificate boundary, including deliberate corruptions."""

import contextlib
import copy
from fractions import Fraction as F
import importlib.util
import io
import json
from pathlib import Path
import tempfile
import unittest

import audit
import blocks
import chart
import examples
import four_bound
import lift
import table

BASE = Path(__file__).resolve().parent
AREA = [[1, 0], [0, 1], [1, 1], [2, -1]]


def load(name):
    return json.loads((BASE / name).read_bytes())


class LiftTests(unittest.TestCase):
    def test_example(self):
        p = table.make(AREA, 2)
        self.assertEqual(p["layers"]["2"], [1, 1, 1, 1, 2, 3])
        n, m, entries, stats = lift.certify(p)
        self.assertEqual(stats["error"], "0")
        self.assertEqual(stats["test_count"], 1)
        self.assertEqual(lift.chart(n, list(range(m)), entries), AREA)
        rec = blocks.bracket(lift.lift(p)["rows"], m)
        self.assertEqual(blocks.verify(rec), 6)
        self.assertEqual(audit.audit(rec), 6)
        self.assertEqual(audit.compare(rec, p), (3, 0))

    def test_other_choice_of_sign(self):
        p = table.make(AREA, 2)
        p["layers"]["2"][-1] = 1
        n, _, x, _ = lift.certify(p)
        self.assertEqual(lift.chart(n, [0, 1], x)[3], [2, 1])
        wrong = blocks.bracket(AREA, 2)
        with self.assertRaisesRegex(ValueError, "ratios"):
            audit.compare(wrong, p)

    def test_published_workflow(self):
        import subprocess
        import sys

        original = BASE.parent / "certificates/frames/m4.json"
        source = load(original)
        self.assertEqual(table.from_record(source, 19), load("tables/block4.json"))
        with self.assertRaises(ValueError):
            table.from_record(dict(source, rank=3))
        with self.assertRaises(ValueError):
            table.from_record(dict(rows=source["rows"]))
        with tempfile.TemporaryDirectory() as d:

            def command(name, *args):
                subprocess.run(
                    [
                        sys.executable,
                        "-B",
                        "-O",
                        str(BASE / (name + ".py")),
                        *map(str, args),
                    ],
                    cwd=d,
                    check=True,
                    stdout=subprocess.PIPE,
                )

            for i in range(2):
                command("table", original, "input.json", "--bits", 19)
                command("lift", "input.json", "--out", "basis.json")
                command("blocks", "basis.json", "--make", "score.json")
                command("audit", "score.json", "--table", "input.json")
                self.assertEqual(
                    load(Path(d) / "score.json"), load("lifts/block4.json")
                )

    def test_big_cli_denominator(self):
        self.assertEqual(blocks.denominator("1" + "0" * 5000), 10**5000)
        import argparse

        for bad in ("1.5", "2e3", "-1", "NaN", ""):
            with self.assertRaises(argparse.ArgumentTypeError):
                blocks.denominator(bad)

    def test_rounding(self):
        p, z, k = examples.build("block4", 19)
        self.assertEqual(z, load("lifts/block4.json"))
        self.assertEqual(audit.audit(z), k)
        width, err = audit.compare(z, p)
        self.assertEqual(width, F(190128, 59365))
        self.assertGreater(err, 0)
        self.assertLess(err, F(14, 10**6))
        self.assertEqual(k, 35)

    def test_exact_flags(self):
        for n in (5, 6, 7):
            source = load(f"flags/n{n}.json")
            p = table.make(source["rows"], "flag")
            recovered = lift.lift(p)
            self.assertEqual(F(recovered["summary"]["error"]), 0)
            rows = recovered["rows"]
            for i, column in enumerate(zip(*rows, strict=True)):
                for j in range(i):
                    self.assertEqual(
                        sum(v * w[j] for v, w in zip(column, rows, strict=True)), 0
                    )
            z = blocks.bracket(rows, "flag")
            self.assertEqual(z["lo"], source["lo"])
            self.assertEqual(audit.audit(z), 2**n - 1)
            self.assertEqual(audit.compare(z, p)[1], 0)

    def test_order_and_layer_scaling(self):
        p = load("tables/flag5.json")
        q = copy.deepcopy(p)
        for j, layer in q["layers"].items():
            q["layers"][j] = [x * (2 + int(j)) ** 12 for x in layer]
        self.assertEqual(lift.lift(p), lift.lift(q))
        z = load("lifts/flag5.json")
        self.assertGreater(audit.compare(z, q)[1], 0)
        q["layers"]["2"].reverse()
        with self.assertRaises(ValueError):
            lift.lift(q)
        with self.assertRaises(ValueError):
            audit.compare(z, q)

    def test_four_label_exception(self):
        p = dict(
            version="absolute-1",
            n=4,
            rank="flag",
            layers={
                "0": [1],
                "1": [1] * 4,
                "2": [1, 2, 1, 1, 2, 1],
                "3": [1] * 4,
                "4": [1],
            },
        )
        with self.assertRaises(ValueError):
            lift.lift(p)
        p.update(rank=2, layers={"2": p["layers"]["2"]})
        with self.assertRaises(ValueError):
            lift.lift(p)

    def test_bad_structure(self):
        p = load("tables/flag5.json")
        z = load("lifts/flag5.json")
        for change in [
            lambda d: d.update(n=5.0),
            lambda d: d.update(version="absolute-2"),
            lambda d: d.update(missing="extra key"),
            lambda d: d["layers"].pop("0"),
            lambda d: d["layers"]["3"].pop(),
            lambda d: d["layers"].update({"5": [True]}),
            lambda d: d["layers"].update({"1": [0] * 5}),
            lambda d: d["layers"].update({"0": "1"}),
        ]:
            q = copy.deepcopy(p)
            change(q)
            with self.assertRaises(ValueError):
                lift.lift(q)
            with self.assertRaises(ValueError):
                audit.compare(z, q)

    def test_excessive_error(self):
        p = table.make(AREA, 2)
        p["layers"]["2"][-1] = 2
        with self.assertRaisesRegex(ValueError, "tolerance"):
            lift.lift(p)
        with self.assertRaisesRegex(ValueError, "four-label"):
            audit.compare(blocks.bracket(AREA, 2), p)


class ExactTests(unittest.TestCase):
    def test_corrupt_score(self):
        base = blocks.bracket(AREA, 2)
        for changes in [
            dict(rank=True),
            dict(hi=True),
            dict(den=-1),
            dict(rows=[[True, 0], *AREA[1:]]),
            dict(witness=[1, 1]),
            dict(witness=[True, 2]),
            dict(version=1),
            dict(lo=base["hi"], hi=base["hi"] + 1),
            dict(lo=base["lo"] - 1, hi=base["lo"]),
        ]:
            for check in (audit.audit, blocks.verify):
                with self.assertRaises(ValueError):
                    check(dict(base, **changes))

    def test_singular_and_equality(self):
        for rows in (AREA[:3] + [[2, 2]], [[0, 1], [0, 1]]):
            with self.assertRaises(ValueError):
                blocks.bracket(rows, 2)
        # The score 3/5 is an exact upper endpoint.
        z = blocks.bracket([[3], [4]], 1, 10)
        self.assertEqual((z["lo"], z["hi"]), (5, 6))
        self.assertEqual(blocks.verify(z), audit.audit(z))
        with self.assertRaises(ValueError):
            blocks.bracket([[1], [10000]], 1, 100)

    def test_selected_indices_and_chart(self):
        self.assertEqual(len(chart.verify()), 16)
        for bad in ([0, 0], [1, 0], [True], [-1], [525]):
            with self.assertRaisesRegex(ArithmeticError, "indices"):
                four_bound.check(6, None, bad, None)

    def test_large_certificate_and_interruption(self):
        from decimal import Decimal
        from unittest.mock import patch
        import records
        import sys

        before = sys.get_int_max_str_digits()
        obj = load("tables/flag7.json")
        for key, values in obj["layers"].items():
            obj["layers"][key] = [x + 1 for x in values]
        x = lift.lift(obj)
        places = max(
            len(format(Decimal(abs(k)), "f")) for row in x["rows"] for k in row
        )
        self.assertEqual(places, 6317)
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "lift.json"
            with patch.object(records.os, "link", side_effect=OSError("interrupted")):
                with self.assertRaises(OSError):
                    lift.write_once(path, x)
            self.assertFalse(path.exists())
            self.assertEqual(list(path.parent.iterdir()), [])
            with self.assertRaises(ValueError):
                lift.write_once(path, dict(bad=float("nan")))
            self.assertFalse(path.exists())
            lift.write_once(path, x)
            self.assertEqual(records.read_file(path), x)
            self.assertEqual(audit.load_exact(path), x)
            lift.write_once(path, x)
            z = 10**6400 + 1
            self.assertEqual(records.rational_text(F(z, 2)), "1" + "0" * 6399 + "1/2")
            self.assertEqual(sys.get_int_max_str_digits(), before)

    def test_compare_requires_true_score(self):
        z = load("lifts/flag5.json")
        z.update(lo=z["lo"] + 1, hi=z["hi"] + 1)
        with self.assertRaisesRegex(ValueError, "lower"):
            audit.compare(z, load("tables/flag5.json"))

    def test_write_once(self):
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / "example.json"
            lift.write_once(path, {"a": [1]})
            before = path.read_bytes()
            lift.write_once(path, {"a": [1]})
            for bad in (True, 2):
                with self.assertRaises(ValueError):
                    lift.write_once(path, {"a": [bad]})
            self.assertEqual(path.read_bytes(), before)


@unittest.skipUnless(
    importlib.util.find_spec("scipy") and importlib.util.find_spec("numpy"),
    "optional numerical search requires SciPy and NumPy",
)
class OptimizerTests(unittest.TestCase):
    def test_fresh_resume_and_corruption(self):
        import forge

        with (
            tempfile.TemporaryDirectory() as d,
            contextlib.redirect_stdout(io.StringIO()),
        ):
            root = Path(d)

            def run(limit=6):
                return forge.loop(root, 3, 0, 2, 789, limit, root / "output")

            best = run()
            result = load(root / "output/n3.json")
            self.assertEqual(blocks.verify(result), 7)
            self.assertEqual(audit.audit(result), 7)
            self.assertEqual(run(), best)
            with self.assertRaises(ValueError):
                run(limit=7)
            path = root / "3/case-00000.json"
            good = load(path)
            for patch in (
                {"score": float("nan")},
                {"input": False},
                {"input": 0},
                {"u": [[0]]},
                {"steps": True},
                {"score": 1.0},
            ):
                path.write_text(json.dumps(dict(good, **patch)))
                with self.assertRaises(ValueError):
                    run()
            self.assertEqual(load(root / "output/n3.json"), result)


if __name__ == "__main__":
    unittest.main()
