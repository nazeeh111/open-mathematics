"""Small complete examples, half-steps and perturbed certificates."""
import copy
from fractions import Fraction as F
from itertools import combinations,product
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
import audit
import box
import cell
import decode
import enclosure

HERE = Path(__file__).resolve().parent
SMALL = {"rows":[[1,0],[0,1],[1,1]]}
FIVE = {"rows":[[x*x,x,1] for x in range(-2,3)]}
SEVEN = cell.read(HERE.parent/"orbits/unit/random-4.json")


def solve(a):
    return {"one":cell.solve(a,[1,3,15]),"box":box.solve(a)}


class TestGrid(unittest.TestCase):
    def test_radical_sum(self):
        # Includes exact half-integer cases on both sides.
        for x,y in product(range(20),repeat=2):
            self.assertEqual(cell.code_sum(F(x*x,16),F(y*y,16)),(x+y+2)//4)
        self.assertEqual(cell.code_sum(F(1,2),F(1,2)),1)
        self.assertEqual(cell.code_sum(F(1,2),F(3,4)),2)

    def test_normal(self):
        v = cell.normal([[0,2,1],[3,-1,2]])
        self.assertIn(v,[[5,3,-6],[-5,-3,6]])
        with self.assertRaises(ValueError):
            cell.normal([[1,1,0],[2,2,0]])

    def test_bounds(self):
        self.assertEqual(cell.solve(SMALL,[3])["h2"],[1,2])
        for a in (SMALL,FIVE,SEVEN):
            rec = solve(a)
            audit.both(a,rec)
            for row in rec["one"]["distances"]:
                self.assertEqual(row["upper"],row["lower"]+1)

    def test_threshold(self):
        a = cell.directions(SEVEN)
        ns = cell.normal_table(a)
        h = list(cell.splits(a,ns))
        first = min(o.y for o in h)
        self.assertEqual(min(o.level() for o in h if o.y==first),146)
        for L in [145,146,255]:
            x = cell.scan(h,L,9)
            inv2 = 10**18/(first*L*L)
            if L<146:
                self.assertLess(x["upper"]**2,inv2)
            else:
                self.assertLessEqual(x["lower"]**2,inv2)
                self.assertGreaterEqual(x["upper"]**2,inv2)

    def test_large_L(self):
        r = cell.solve(SMALL,[2**100],digits=44)
        audit.one(SMALL["rows"],audit.norms(SMALL["rows"]),r)

    def test_cell_edge(self):
        # Artificial, rational p=q=1 and rho=0.
        x = cell.Split(0,(1,),F(1),F(1),F(0),F(0))
        self.assertEqual(x.possible(1,F(0)),0)
        self.assertEqual(x.possible(1,F(1,4)),1)
        # With one interval the norm condition fails before the width
        # constraint. At two intervals the width alone is sharp.
        self.assertIsNone(x.possible(1,F(1,2)-F(1,10**25)))
        self.assertEqual(x.possible(2,F(1,4)-F(1,10**25)),1)
        self.assertIsNone(x.possible(2,F(1,4)))
        self.assertIsNone(x.possible(1,F(1,2)))
        self.assertEqual(x.level(),2)

    def test_full_spark(self):
        for item in [{},None,{"rows":[[1,1],[0,1],[False,2]]},
                     {"rows":[[1,2],[3,4],[2,4]]},{"rows":[[0,0],[0,1],[1,1]]}]:
            for f in [box.solve,lambda x:cell.solve(x,[100])]:
                with self.assertRaises(ValueError):
                    f(item)

    def test_label_tampering(self):
        rec = solve(FIVE)
        for k in range(9):
            r = copy.deepcopy(rec)
            a,b = r["one"],r["box"]
            if k==0:
                a["h2"][0] += 1
            if k==1:
                a["threshold"] += 1
            if k==2:
                a["distances"][0]["lower"] += 1
            if k==3:
                a["distances"][1]["code"] = False
            if k==4:
                b["upper"] = b["lower"]
            if k==5:
                b["sign"][0] = 0
            if k==6:
                a["i"] = True
            if k==7:
                b["block"][0] = b["block"][1]
            if k==8:
                b["digits"] = 1.0
            with self.subTest(k=k),self.assertRaises(ValueError):
                audit.both(FIVE,r)

    def test_decoder(self):
        case = cell.read(HERE/"sample.json")
        r = decode.run(case)
        self.assertEqual(enclosure.verify(case,r),F(169,45000))
        self.assertEqual(r["signal"],[[2,5],[-4,15]])
        for field in ["signal","support","axis","weights","uniform_squared","radius_squared","vertices"]:
            with self.subTest(field=field),self.assertRaises(ValueError):
                enclosure.verify(case,dict(r,**{field:None}))

    def test_zero_and_signed(self):
        case = cell.read(HERE/"sample.json")
        for x in [[0,0,0],[1,1,1],[2,1,0],[15,0,9]]:
            a = dict(case,codes=x)
            result = decode.run(a)
            self.assertGreaterEqual(enclosure.verify(a,result),0)
        with self.assertRaises(ValueError):
            decode.run(dict(case,codes=[0,0,15]))

    def test_center(self):
        points = [(F(1),F(2)),(F(-1),F(0)),(F(1),F(0))]
        z,r,c,w = decode.enclosing(points)
        self.assertEqual((z,r),((0,1),2))
        self.assertEqual(sum(w),1)
        self.assertEqual(set(c).difference(points),set())

    def test_save(self):
        with TemporaryDirectory() as t:
            path = Path(t)/"sub"/"out.json"
            out = solve(SMALL)
            cell.save(out,path)
            cell.save(out,path)
            with self.assertRaises(ValueError):
                cell.save({},path)
            self.assertEqual(cell.read(path),out)

    def test_nonfinite(self):
        try:
            import trial_check
        except ImportError as e:
            self.skipTest(str(e))
        for x in [float("inf"),float("nan"),-float("inf")]:
            self.assertFalse(trial_check.close(2.0,x))
            self.assertFalse(trial_check.close(x,2.0))
        self.assertTrue(trial_check.close(2.,2.+1e-12))

    def test_gradient(self):
        try:
            import improve
        except ImportError as e:
            self.skipTest(str(e))
        np = improve.np
        rows = improve.normalize(np.array(SEVEN["rows"],dtype=float))
        idx = improve.indices(*rows.shape)
        h,delta,pred = improve.directions_at(rows,idx,1e-7)
        new = improve.profile(improve.normalize(rows+delta),idx)
        self.assertGreater(pred,0)
        self.assertLess(new,h)
        self.assertLess(abs(1-new/h-pred),1e-8)

    def test_checkpoint(self):
        try:
            import improve
        except ImportError as e:
            self.skipTest(str(e))
        with TemporaryDirectory() as t:
            folder = Path(t)
            improve.improve(SEVEN,1,folder)
            result = improve.improve(SEVEN,3,folder)
            self.assertEqual(result,improve.improve(SEVEN,3))
            with self.assertRaises(ValueError):
                improve.improve(FIVE,2,folder)
            (folder/"step-00000.json").write_text('{"matrix":[1],"step":1}')
            with self.assertRaises(ValueError):
                improve.improve(SEVEN,3,folder)


if __name__=="__main__":
    unittest.main()
