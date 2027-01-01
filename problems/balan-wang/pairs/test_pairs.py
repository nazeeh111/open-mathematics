"""Checks for the two-block proof reader, constructions and signal witnesses."""
from copy import deepcopy
from fractions import Fraction as F
from itertools import combinations,product
from math import comb,prod
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import unittest

import certificate as cert
import find
import signals
import slots
from compact import det


HERE = Path(__file__).resolve().parent
FIVE = {"rows":[[1,i,i*i] for i in range(-2,3)]}
SIX = {"rows":[[1,i,i*i] for i in range(-2,4)]}
MEDIUM = {"rows":[[i**2,2,i,i**3] for i in range(-4,3)]}
SMALL = {"rows":[[1,0],[0,1],[1,1]]}


def table(a):
    n,m = len(a),len(a[0])
    return {b:det([a[i] for i in b])**2 for b in combinations(range(n),m)}


def read(key):
    data = json.loads((HERE.parent/"orbits/unit"/(key+".json")).read_text())
    rec = json.loads((HERE/"records"/(key+"-0-exact.json")).read_text())
    return data,rec


class Pairs(unittest.TestCase):
    def test_contraction(self):
        a = MEDIUM["rows"]
        d = table(a)
        for k in range(7):
            u = find.contract(a,k)
            ids = [i for i in range(7) if i!=k]
            ratios = {F(t,d[tuple(sorted([k]+[ids[i] for i in b]))]) for b,t in table(u).items()}
            self.assertEqual(len(ratios),1)
            self.assertGreater(ratios.pop(),0)

    def test_chart(self):
        a = SIX["rows"]
        a = [[r[1],r[0],r[2]] for r in a]
        d = table(a)
        for b in d:
            c = find.other(b,len(a))
            t,m = find.chart(a,b,c)
            self.assertEqual(t*t,d[b])
            for i,j in product(range(3),repeat=2):
                target = tuple(sorted(set(b)-{b[i]}|{c[j]}))
                self.assertEqual(m[j][i]**2,d[target])

    def test_fourth_root(self):
        for x in (F(0),F(1,7),F(10**110),F(1,10**90),F(81,16)):
            for power in (2,4):
                for digits in (1,13,40):
                    value = F(cert.upper(x,power,digits))
                    self.assertLessEqual(x,value**power)
                    self.assertTrue(value==0 or (value-F(1,10**digits))**power<x)

    def test_conditional_masses(self):
        for source,shared in ((SIX,None),(FIVE,2),(MEDIUM,0)):
            a = source["rows"]
            n = len(a)
            ids = [i for i in range(n) if i!=shared]
            w = tuple(1 if i==shared else 2**i+7 for i in range(n))
            z,h = cert.probabilities(tuple(map(tuple,a)),w,shared,tuple(ids))
            d = {b:v*prod(w[i] for i in b) for b,v in table(a).items()
                 if shared is None or shared in b}
            self.assertEqual(z,sum(d.values()))
            self.assertEqual(h,tuple(sum(v for b,v in d.items() if i in b) for i in ids))

    def test_all_gains(self):
        for source,k in ((SIX,None),(FIVE,0),(SMALL,1)):
            rec = find.generate(source,k)
            answer = cert.verify(source,rec)
            a = source["rows"]
            d = table(a)
            n = len(a)
            p,r = answer["first"],answer["second"]
            for w in product((1,3,213),repeat=n):
                u = {b:h*prod(w[i] for i in b) for b,h in d.items()}
                value = F(len(u)**2*u[p]*u[r],sum(u.values())**2)
                self.assertLessEqual(value,answer["volume4"])

    def test_singularity_outside_record(self):
        # The gap argument for verification only needs full column rank.
        x = {"rows":[[1,0],[1,0],[0,1],[0,1]]}
        r = dict(format="critical-pair-v1",first=[0,2],shared=None,
                 exchange=[0,1],weights=[1]*4)
        v = cert.verify(x,r)
        self.assertEqual(v["loss"],0)
        self.assertEqual(v["trial4"],F(9,4))
        r["exchange"]=[0,3]
        with self.assertRaises(ValueError):
            cert.verify(x,r)

    def test_shift_invariance(self):
        src,r = read("random-4")
        opt = cert.verify(src,r)
        x = deepcopy(r)
        x["weights"] = [v*7 if i!=0 else v for i,v in enumerate(x["weights"])]
        u = cert.verify(src,x)
        self.assertEqual(u["trial4"],opt["trial4"])
        self.assertEqual(u["omega2"],opt["omega2"])
        self.assertGreaterEqual(u["loss"],opt["loss"])

    def test_residual_rejection(self):
        src,r = read("random-4")
        bad = deepcopy(r)
        bad["weights"][2] *= 2**30
        with self.assertRaisesRegex(ValueError,"residual"):
            cert.verify(src,bad)

    def test_baseline_three(self):
        src,r = read("random-3")
        v = cert.verify(src,r)
        self.assertGreater(v["trial4"],1)
        self.assertLess(v["omega2"],1)

    def test_malformed(self):
        s,r = read("random-4")
        for key,value in (("first",[0,1,2,2]),("first",[1,2,3,4]),("first",[False,1,2,3]),
                          ("shared",False),("shared",None),("exchange",[0,1]),
                          ("weights",[True]*7),("weights",[2]*7),("weights",[1]*6),
                          ("format","fake"),("extra",0)):
            bad = deepcopy(r)
            bad[key] = value
            with self.subTest(field=key),self.assertRaises(ValueError):
                cert.verify(s,bad)

    def test_no_rank(self):
        src,r = read("random-4")
        x = {"rows":[[1,2,3,4] for i in range(7)]}
        with self.assertRaises(ValueError):
            cert.verify(x,r)
        with self.assertRaises(ValueError):
            find.generate(SIX,0)
        with self.assertRaises(ValueError):
            find.generate(FIVE,0,trial_weights=[1]*3)

    def test_swap_orientation(self):
        src,r = read("random-5")
        results = cert.verify(src,r)
        a,b = results["first"],results["second"]
        i,j = r["exchange"]
        r["first"] = sorted(set(a)-{i}|{j})
        r["exchange"] = [j,i]
        rev = cert.verify(src,r)
        self.assertEqual(rev["omega2"],results["omega2"])
        self.assertGreaterEqual(rev["volume4"],results["volume4"])
        x = signals.construct(src,{},r)
        self.assertLessEqual(signals.check(src,{},x)[0],results["omega2"])

    def test_greedy_and_exhaustive(self):
        a = find.contract(MEDIUM["rows"],2)
        w = [1,9,87,4,2,73]
        h = find.greedy(a,w)
        d = table(a)
        v = {b:s*prod(w[i] for i in b) for b,s in d.items()}
        def cost(b):
            return v[b]*v[find.other(b,len(a))]
        self.assertLessEqual(cost(h)*len(v)**2,sum(v.values())**2)
        self.assertEqual(cost(find.exhaustive(a)),min(map(cost,d)))
        self.assertLessEqual(cost(find.improve(a,h,4)[0]),cost(h))

    def test_exact_exchange(self):
        # The smallest product can miss the steepest edge.
        data = {"rows":[[1,t,t*t,t**3] for t in (17,32,50,60,66,69,74,92)]}
        w = [11110656,107484520,1415234275,8844038775,
             25811787375,22694918400,4447879150,39569761]
        with TemporaryDirectory() as t:
            opts = dict(exact=True,trial_weights=w,work=Path(t))
            first = find.generate(data,None,**opts)
            best = find.generate(data,None,objective="omega",**opts)
            self.assertEqual(cert.verify(data,first)["omega2"],F(115,33592))
            u = cert.verify(data,best)["omega2"]
            self.assertLessEqual(u,F(91125,37858184))
            # Check via all labeled adjacent blocks with *squared* determinants.
            d = table(data["rows"])
            val = {b:s*d[find.other(b,8)] for b,s in d.items()}
            self.assertEqual(u*u,min(F(h,k) for a,h in val.items() for b,k in val.items()
                                     if len(set(a)-set(b))==1))
            self.assertEqual(best,find.generate(data,None,objective="omega",**opts))

    def test_shared_exchange(self):
        # Nine sensors. The two optima have zero residual in one field.
        data = {"rows":[[0,0,0,0,1]]+[[1,t,t*t,t**3,t**4] for t in [0,1,2,5,6,7,8,13]]}
        w = [66,286,364,1001,1716,1144,286,1]
        for obj,k,vol in [("volume",35,1002001),("omega",36,1500625)]:
            x = find.generate(data,0,exact=True,trial_weights=w,objective=obj)
            r = cert.verify(data,x)
            self.assertEqual(r["loss"],0)
            self.assertEqual(r["omega2"],F(1,k*k))
            self.assertEqual(r["trial4"],F(vol,154618822656))

    def test_saved_swap(self):
        src,r = read("random-4")
        w = r["weights"][1:]
        with TemporaryDirectory() as t:
            folder = Path(t)
            find.generate(src,0,work=folder,trial_weights=w)
            r.update(first=[0,1,4,6],exchange=[1,3])
            cert.verify(src,r)
            (folder/"start-000000.json").write_text(json.dumps(r))
            with self.assertRaisesRegex(ValueError,"best exchange"):
                find.generate(src,0,work=folder,trial_weights=w)

    def test_resume(self):
        with TemporaryDirectory() as t:
            folder = Path(t)
            find.generate(FIVE,0,work=folder,starts=2)
            before = (folder/"start-000001.json").read_bytes()
            x = find.generate(FIVE,0,work=folder,starts=4)
            self.assertEqual(x,find.generate(FIVE,0,starts=4))
            self.assertEqual(before,(folder/"start-000001.json").read_bytes())
            with self.assertRaises(ValueError):
                find.generate(FIVE,1,work=folder)
            (folder/"start-000001.json").write_text("{}")
            with self.assertRaises(ValueError):
                find.generate(FIVE,0,work=folder,starts=4)

    def test_exhaustive_rereads_candidates(self):
        with TemporaryDirectory() as t:
            folder = Path(t)
            best = find.generate(FIVE,0,work=folder,exact=True)
            path = folder/"start-000000.json"
            proposals = []
            for s in combinations(range(1,5),2):
                d = deepcopy(best)
                d["first"] = [0]+list(s)
                d["exchange"] = [s[0],min(set(range(1,5))-set(s))]
                proposals.append((cert.verify(FIVE,d)["trial4"],d))
            worst,d = max(proposals,key=lambda t:t[0])
            self.assertGreater(worst,cert.verify(FIVE,best)["trial4"])
            path.write_text(json.dumps(d,sort_keys=True,indent=2)+"\n")
            with self.assertRaisesRegex(ValueError,"different output"):
                find.generate(FIVE,0,work=folder,exact=True)

    def test_witness(self):
        s,r = read("random-4")
        p = cert.verify(s,r)
        for k in (1,33,10**20):
            settings = {"squared_gains":[1,3,2,7,k,9,k**2],
                        "map":[[1,k,0,0],[0,1,0,0],[0,0,1,0],[1,k,1,1]]}
            x = signals.construct(s,settings,r)
            bound,items = signals.check(s,settings,x)
            self.assertLessEqual(bound,p["omega2"])
            self.assertEqual(len(items),1)
            self.assertGreater(bound,0)

    def test_corrupt_signals(self):
        s,r = read("random-4")
        x = signals.construct(s,{},r)
        x["y"] = [-t for t in x["x"]]
        with self.assertRaises(ValueError):
            signals.check(s,{},x)
        for opts in ({"map":[[1]]},{"map":[[1]*4]*4},{"squared_gains":[1]*6+[0]}):
            with self.assertRaises(ValueError):
                signals.construct(s,opts,r)

    def test_slots(self):
        for n in range(2,48):
            for m in range(1,n):
                self.assertLessEqual(slots.check(slots.plan(n,m)),n)
        for n,m in ((1023,511),(1021,401),(145,32),(341,222),(222,7),(257,250),(330,126)):
            p = slots.plan(n,m)
            self.assertLessEqual(slots.check(p),n)
        self.assertEqual(slots.check(slots.plan(1021,401)),99)

    def test_bad_slots(self):
        p = slots.plan(23,11)
        p["slots"][1][0] *= 2
        with self.assertRaises(ValueError):
            slots.check(p)
        with self.assertRaises(ValueError):
            slots.plan(3,3)


if __name__=="__main__":
    unittest.main()
