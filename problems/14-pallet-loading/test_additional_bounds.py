"""Regression tests for the shared polynomial dispatcher."""
from dataclasses import replace
from unittest import TestCase, main
from unittest.mock import patch

import additional_bounds as bounds
from audit_area_kernel import crossed
from classify import classify
from effective import decide
from gap_return import gap_plan
from split_patterns import Family, Endpoints


class DispatchTests(TestCase):
    def test_wall_thresholds(self):
        # Hold the residues fixed and add one period at the two thresholds.
        h = 10**82
        k = 100*h*h
        Q = k*k
        c = 2*10**23
        for h, k, Q, m, factor, denominator in (
            (4, 2, 2**130, 5*10**10, 25*2*10**20, 1),
            (h, k, Q, c, c*c*k*(Q+1), h*(Q+1)+1),
        ):
            W, H, a, b, _ = crossed(h, k, Q, m, 0)
            period = a*b
            first = (factor*period**2-denominator*W*H-1)//(denominator*W*period)+1
            args = crossed(h, k, Q, m, first)
            self.assertIsNone(bounds.large_pallet(*crossed(h, k, Q, m, first-1)))
            answer = classify(*args)
            self.assertEqual((answer.result, answer.proof), ("YES", "large-wall waste bound"))
            self.assertIs(decide(*args), True)
            self.assertEqual(classify(*args[:4], args.n+1).result, "NO")

    def test_array_families(self):
        for f in (Family(2, 3, 2, 3), Endpoints(15, 2, 3, 5)):
            W,H,a,b,n = f.inputs
            for args in (f.inputs, (3*H+1, 3*W+2, 3*b, 3*a, n)):
                out = classify(*args)
                self.assertEqual(out.result, "YES")
                self.assertTrue(bounds.verify_array_plan(*args, out.witness))
                z = out.witness.array
                side = range(z.R+z.T)  # only for the two small examples
                grids = [z.grid_at(i,j,a,b) for i in side for j in side]
                self.assertTrue(bounds.verify_grids(*args, grids+list(out.witness.grids)))
                self.assertIs(decide(*args), True)
                self.assertFalse(bounds.verify_array_plan(*args[:4], n+1, out.witness))
        u = 2**700+3
        args = Family(u, u+1, u+2, u+3).inputs
        answer, _, proof = bounds._pattern(*args)
        self.assertTrue(answer and bounds.verify_array_plan(*args, proof))
        self.assertEqual(len(proof.grids), 3)
        for f in (Family(3, 4, 0, 5), Family(4, 3, 5, 0), Family(3, 3, 0, 0)):
            self.assertFalse(bounds._pattern(*f.inputs)[0])
            self.assertTrue(bounds._pattern(*f.inputs[:4], f.optimum)[0])

    def test_corrupt_array(self):
        args = Family(2, 3, 2, 3).inputs
        plan = bounds._pattern(*args)[2]
        top, *other = plan.grids
        for bad in (None, (), plan.array, replace(plan, array=replace(plan.array, R=True)),
                    replace(plan, grids=()), replace(plan, grids=list(plan.grids)),
                    replace(plan, grids=(replace(top, y=0), *other)),
                    replace(plan, grids=(replace(top, rows=False), *other)),
                    replace(plan, grids=(top, top)), replace(plan, grids=(top,))):
            self.assertFalse(bounds.verify_array_plan(*args, bad))

    def test_joint_sample_certificate(self):
        for args in ((109,109,7,12,141), (214,116,11,17,132)):
            out = classify(*args)
            self.assertEqual((out.result, out.proof), ("NO", "no common sampled split"))
            self.assertTrue(bounds.sample_certificate.verify(*args, out.witness))
            self.assertFalse(bounds.sample_certificate.verify(*args, ((), (), ())))
            self.assertFalse(bounds.sample_certificate.verify(*args[:4], args[4]-1, out.witness))
        # Skipping the optional proof must leave the negative decision intact.
        with patch.object(bounds, "SPARSE_BITS", 0):
            self.assertEqual(bounds._split_bounds(*args),
                             (False, "no common sampled split", None))

    def test_three_strengths(self):
        # Passing one test does not establish a packing.
        args = (37,30,3,8,46)
        self.assertEqual(bounds.sample_split.split(*args), 18)
        self.assertEqual(bounds._split_bounds(*args)[:2], (False, "saturated line obstruction"))
        self.assertEqual(classify(112,101,13,7,124).proof, "saturated line obstruction")
        self.assertEqual(classify(164,135,23,7,137).proof, "incompatible orientation counts")
        args = (117,92,7,12,128)
        self.assertTrue(bounds.saturated_lines.partition_fits(*args, 80, cutoff=32))
        out = classify(*args)
        self.assertEqual((out.result, out.proof), ("NO", "incompatible degree profiles"))
        self.assertIs(decide(*args), False)
        # Formerly unresolved. W mod 5 and 11 and H mod 5 and 11
        # force N=45, D=44. The crossed case would need H>=3*N+D=179.
        args = 122,124,5,11,275
        self.assertEqual(bounds._split_bounds(*args),(False,"three vacancies",None))
        with patch.object(bounds, "small_waste", return_value=None):
            self.assertIsNone(bounds._split_bounds(*args))
        board = 2860598462502,411563,19,27438
        self.assertEqual(classify(*board, gap_plan(*board).upper).proof, "central residue bound")

    def test_degree_guards(self):
        # Both the complete orientation interval and a single capacity
        # interval can be enormous. The latter is on the second marking.
        m = 10**100+3
        args = 5*m, 11*m, 5, 11, 2*m
        axes = bounds.degree_profiles._case(*args, m)
        sizes = []
        for row, _ in bounds.degree_profiles._ordered(axes, args[-1], m):
            lo, hi = bounds.degree_profiles._candidate_range(*row)
            sizes.append(hi-lo+1)
        self.assertGreater(sizes[-1], 2**256)
        with patch.object(bounds.degree_profiles, "finite_witness",
                          side_effect=AssertionError("unguarded degree search")):
            with patch.object(bounds.degree_profiles, "_candidate_range",
                              side_effect=AssertionError("unguarded orientation search")):
                self.assertFalse(bounds._degree_exclusion(args, m))
            with patch.object(bounds.scale_bounds, "orientations", return_value=(m, m)):
                self.assertFalse(bounds._degree_exclusion(args, m))
        m = 2**512+7
        args = 55*m+12, 124, 5, 11, 124*m+27
        self.assertEqual(bounds._split_bounds(*args),(False,"three vacancies",None))
        with patch.object(bounds,"small_waste",return_value=None):
            self.assertIsNone(bounds._split_bounds(*args))

    def test_lanes(self):
        args = (199,69,10,13,105)
        out = classify(*args)
        self.assertEqual((out.result, out.proof), ("YES", "packet lane threshold"))
        p = out.witness
        grids = [p.packet(i,j) for i in range(p.schedule.t) for j in range(2*p.schedule.r)]
        self.assertTrue(bounds.verify_grids(*args, grids))
        self.assertFalse(bounds._split_bounds(198,69,10,13,105)[0])


    def test_unequal_lanes(self):
        for W in (4063,4064):
            for args in ((W,497,37,41,1331), (497*3+1,W*3+2,41*3,37*3,1331)):
                ok, name, plan = bounds._split_bounds(*args)
                self.assertEqual(name, "nine and four packets")
                self.assertEqual(ok, W==4064)
                self.assertEqual(plan.minimum,4064)
                self.assertEqual(plan.sample_minimum,4063)
                grids = [plan.packet(i,j) for i in range(plan.t) for j in range(13)]
                self.assertTrue(bounds.verify_grids(*args[:4],plan.count,grids))
                self.assertEqual(classify(*args).result, "YES" if ok else "NO")
                self.assertEqual(decide(*args),ok)

if __name__ == "__main__":
    main()
