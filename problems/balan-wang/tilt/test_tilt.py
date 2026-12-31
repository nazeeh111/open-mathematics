"""Regression checks for the exact certificate, perturbations and solver."""
from contextlib import redirect_stdout
from io import StringIO
import subprocess
import sys
import csv
import json
import math
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
import tempfile
import unittest

import audit
import check
import family
import performance

try:
    import optimize
except ModuleNotFoundError as exc:
    if exc.name not in ("numpy","scipy"):
        raise
    optimize = None


ROOT = Path(__file__).resolve().parent


def triangle():
    return {"format":"volume-weight-1","rows":[[1,0],[0,1],[1,1]],
            "weights":[1]*3,"weak":[0,1],
            "dual":[[[0,1],1],[[0,2],1],[[1,2],1]]}


class ExactCertificate(unittest.TestCase):
    def test_optimum(self):
        out = check.verify(triangle())
        self.assertEqual(out["minimum"],F(1,3))
        self.assertEqual(out["upper"],F(1,3))
        self.assertEqual(out["radius"],0)
        self.assertLess(out["lo"]**2,F(1,3))
        self.assertGreaterEqual(out["hi"]**2,F(1,3))
        self.assertEqual(out["cap2"],F(2,3))

    def test_rounding(self):
        for raw in (F(0),F(4,25),F(1,3),F(1,10**32),F(1)):
            l = check.root(raw,10)
            h = check.root(raw,10,True)
            self.assertLessEqual(l*l,raw)
            self.assertGreaterEqual(h*h,raw)
            self.assertLessEqual(h-l,F(1,10**10))
        self.assertEqual(check.decimal(F(2,7),5,True),"0.28572")

    def test_weak_dual(self):
        # A weak dual is a poor bound but cannot invalidate a good design.
        rec = triangle()
        rec["dual"] = rec["dual"][:1]
        out = check.verify(rec)
        self.assertEqual(out["upper"],F(1,3))
        self.assertGreater(out["entropy"],out["upper"])
        self.assertGreater(out["radius"],0)

    def test_vanishing_marginal(self):
        p,c = [F(1,2)]*4, [F(1),F(0),F(0),F(1)]
        self.assertEqual(check.balance(4,p,c),F(1,2))

    def test_grid(self):
        a = triangle()["rows"]
        for w in product(range(1,5),repeat=3):
            rec = triangle()
            rec["weights"] = list(w)
            out = check.verify(rec,digits=5)
            self.assertLessEqual(out["minimum"],F(1,3))
            self.assertGreaterEqual(out["upper"],F(1,3))
            self.assertGreaterEqual(out["all_parseval"]**2,F(1,3))
            self.assertGreaterEqual(out["all_cap"]**2,F(1,2))
            m = check.masses(a,list(w))
            self.assertEqual(out["minimum"],F(min(m.values()),sum(m.values())))

    def test_singular_unlisted(self):
        rec = triangle()
        rec["rows"][-1] = [2,0]
        rec["dual"] = rec["dual"][:1]
        with self.assertRaisesRegex(ValueError,"singular block"):
            check.verify(rec)

    def test_malformed(self):
        for k,v in [("format",0),("dual",[]),("weights",[True,1,1]),
                    ("weights",[1,0,1]),("rows",[[1,1],[1,0],[1]]),
                    ("dual",[[[0,0],1]]),("dual",[[[1,2],1],[[1,2],2]]),
                    ("weak",[0,4]),("weak",[0,True]),("wrong",1)]:
            rec = triangle()
            rec[k] = v
            with self.subTest(field=k,value=v), self.assertRaises(ValueError):
                check.verify(rec)

    def test_source(self):
        src = triangle()
        src["rows"][2][0] += 1
        with self.assertRaisesRegex(ValueError,"mismatch"):
            check.verify(triangle(),src)

    def test_bad_starting_block(self):
        data = triangle()
        data["weights"] = [2,12,1]
        vals = []
        for b in combinations(range(3),2):
            data["weak"] = list(b)
            out = check.verify(data)
            vals.append((out["lo"],out["hi"]))
        self.assertEqual(len(set(vals)),1)

    def test_rounded_witness(self):
        sample = triangle()
        sample["weights"] = [10,10,9]
        out = check.verify(sample,digits=1)
        self.assertEqual(out["witness"],(0,1))
        self.assertLess(F(90,280),F(100,280))
        text = StringIO()
        with redirect_stdout(text):
            check.display(out,1)
        self.assertIn("upper-endpoint witness",text.getvalue())
        self.assertNotIn("weakest block",text.getvalue())

    def test_invalid_source_flag(self):
        with tempfile.TemporaryDirectory() as tmp:
            source = Path(tmp)/"null.json"
            source.write_text("null")
            p = subprocess.run([sys.executable,"-B","-O",str(ROOT/"check.py"),
                                str(ROOT/"records/random-3.json"),"--source",str(source)],
                               capture_output=True,text=True)
            self.assertNotEqual(p.returncode,0)
            self.assertIn("invalid source file",p.stderr)

    def test_singular_threshold(self):
        # Equality at a root must fail a strict comparison.
        part = [[1,0],[0,3]]
        total = [[4,0],[0,4]]
        self.assertFalse(check.above(part,total,F(1,2)))
        self.assertTrue(check.above(part,total,F(49,100)))
        self.assertFalse(audit.shifted_positive([16,16,3],F(1,2)))

    def test_precision(self):
        rec = triangle()
        rec["weights"][2] = 10**14
        with self.assertRaisesRegex(ValueError,"increase"):
            check.verify(rec,digits=5)
        self.assertGreater(check.verify(rec,digits=12)["lo"],0)

    def test_modified_table(self):
        with (ROOT/"comparison.csv").open() as f:
            row = next(q for q in csv.DictReader(f) if q["design"]=="random-3")
        self.assertEqual(audit.audit(row),10)
        for field,val in [("s_floor","0.99"),("blocks","9"),
                          ("gain_t_floor","2"),("prob_ceil","0"),
                          ("all_t_ceil","-2"),("all_s_ceil","-2"),
                          ("gain_t_floor","-1"),("accuracy_bits","-1")]:
            with self.subTest(field=field), self.assertRaises(ValueError):
                audit.audit(dict(row,**{field:val}))

    def test_family(self):
        family.constants()
        for k in range(2,6):
            for j in range(k-1):
                count,gap,one = family.verify(k,3,j)
                self.assertEqual(count,math.comb(2*k+1,k))
                self.assertTrue(1<=one<=gap)

    def test_family_limits(self):
        for args in [(1,2,0),(2,2,1),(3,0,1),(4,3,-1)]:
            with self.assertRaises(ValueError):
                family.construction(*args)

    def test_finite_noise(self):
        a,b = performance.prove()
        self.assertGreater(a[-1],F("0.45"))
        self.assertGreater(b[-2],F("1.077"))


@unittest.skipIf(optimize is None,"NumPy and SciPy needed for the proposal")
class Proposal(unittest.TestCase):
    def test_triangle(self):
        a = triangle()["rows"]
        z = check.verify(optimize.balanced(a))
        self.assertGreater(z["minimum"],F("0.33333333"))

    def test_resume(self):
        source = json.loads((ROOT/"records/random-4.json").read_text())
        new = optimize.balanced(source["rows"],start=source,steps=2)
        old,now = [check.verify(rec) for rec in (source,new)]
        self.assertGreaterEqual(now["minimum"]/now["entropy"],
                                old["minimum"]/old["entropy"])

    def test_restart_at_more_digits(self):
        old = triangle()
        old["weights"] = [1,1,10**22]
        with self.assertRaisesRegex(ValueError,"increase"):
            check.verify(old,digits=11)
        check.verify(old,digits=12)
        warm = optimize.balanced(old["rows"],start=old,digits=12)
        self.assertGreater(check.verify(warm,digits=12)["lo"],0)

    def test_invalid_restart_flag(self):
        with tempfile.TemporaryDirectory() as tmp:
            null = Path(tmp)/"null.json"
            null.write_text("null")
            out = Path(tmp)/"new.json"
            p = subprocess.run([sys.executable,"-B","-O",str(ROOT/"optimize.py"),
                                str(ROOT/"records/random-3.json"),str(out),"--start",str(null)],
                               capture_output=True,text=True)
            self.assertNotEqual(p.returncode,0)
            self.assertIn("invalid restart file",p.stderr)
            self.assertFalse(out.exists())

    def test_degenerate(self):
        with self.assertRaisesRegex(ValueError,"singular"):
            optimize.balanced([[1,0],[0,1],[0,1]])

    def test_publication(self):
        with tempfile.TemporaryDirectory() as d:
            out = Path(d)/"record.json"
            optimize.publish(out,triangle())
            optimize.publish(out,triangle())
            original = out.read_bytes()
            with self.assertRaisesRegex(ValueError,"in use"):
                optimize.publish(out,{})
            self.assertEqual(original,out.read_bytes())


if __name__ == "__main__":
    unittest.main()
