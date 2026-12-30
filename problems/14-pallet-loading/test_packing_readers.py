"""Five-input examples for the shared packing readers, with physical scaling."""

from dataclasses import asdict
from json import dumps
from pathlib import Path
from unittest import TestCase, main

from classify import classify
from diagonal_arrays import Pallet
from effective import decide
from packing_readers import read_cases, complementary, layers, windows, width_tests
import consecutive_width
import corner_pairs
import corner_pass
import lifted_schedule
import flexible_layers
import grid_growth
import rank_grids
import signed_blocks


EXACT = (
    (80874,5102,221,341,5474),
    (269720,9396,407,628,9914),
    (7474,721,55,61,1605),
    (25149,2847,121,129,4586),
    (25155,2847,121,129,4587),
    (25156,2847,121,129,4588),
    (25160,2847,121,129,4589),
    (755,1349,13,15,5223),
    (141275217,549665,10584,10565,694456),
    (133217147,1661884,11303,11223,1745252),
    (20,20,3,5,26),
    (84,49,5,7,117),
    (133268927,1752520,11234,11155,1863751),
    (*grid_growth.board(8,4,9),52997),
)


class ReaderTests(TestCase):
    def test_shared(self):
        for A,B,a,b,n in EXACT:
            for board in ((A,B,a,b),(5*B+2,5*A+4,5*b,5*a)):
                for count in (n,n+1):
                    args = board+(count,)
                    expected = count == n
                    branch = read_cases(*args)
                    if branch is not None:
                        self.assertIs(branch[0],expected,args)
                        self.assertTrue(dumps(asdict(classify(*args))))
                    self.assertEqual(classify(*args).result, "YES" if expected else "NO", args)
                    self.assertIs(decide(*args),expected,args)

    def test_corners(self):
        for t,answer in ((4,True),(6,False),(7,True)):
            args = corner_pairs.board(11,t,1,1)
            self.assertIs(complementary(*args)[0],answer)
            self.assertTrue(complementary(*args[:4],args[-1]-1)[0])
        args = 755,1349,13,15,5223
        self.assertLess(corner_pairs.bounds(*args[:4]).upper,args[-1])
        ok, _, proof = complementary(*args)
        self.assertTrue(ok and corner_pass.check(*args,proof))

    def test_signs(self):
        args = EXACT[2]
        code = Path(__file__).with_name("signed-1605.bits").read_text()
        self.assertEqual(windows(*args)[2],code)
        self.assertTrue(signed_blocks.verify_bits(*args,code))
        self.assertFalse(signed_blocks.verify_bits(*args[:4],args[-1]+1,code))
        self.assertIsNone(windows(100,100,3,7,300))

    def test_widths(self):
        for args in EXACT[3:7]:
            ok,_,word = width_tests(*args)
            self.assertTrue(ok and consecutive_width.verify(*args,word))
            self.assertFalse(consecutive_width.verify(*args,word+"0"))
        self.assertIsNone(width_tests(25150,2847,121,129,4587))

    def test_staircase(self):
        args = EXACT[-2]
        cert = layers(*args)[2]
        self.assertTrue(flexible_layers.verify(*args, cert))
        self.assertEqual(len(cert.panels[0].boxes), 250)
        self.assertEqual(cert.tile(args[-1]),(133257693,1741365,11234,11155))
        self.assertIsNone(flexible_layers.decide(
            2340177221170016,6627527372,46673041,46672691,7119858092))

    def test_diagonal_criterion(self):
        for (a,t,p,q), loss in (
                ((13,10,2,2),0), ((17,14,2,2),1), ((17,15,2,2),0),
                ((5,3,0,0),1), ((17,15,10,0),1), ((7,1,0,0),0),
                ((2**516+1,4*2**512+1,2**256,2**256),0)):
            W,H,u,v,top = corner_pairs.board(a,t,p,q)
            for dims in ((W,H,u,v),(7*H+5,7*W+1,7*v,7*u)):
                reader = Pallet(*dims)
                self.assertEqual(reader.capacity, top-loss)
                for n in (top-loss,top-loss+1):
                    args = dims+(n,)
                    ok, name, proof = complementary(*args)
                    self.assertIs(ok,n==top-loss,args)
                    if name == "diagonal array":
                        self.assertEqual(proof[-1],reader.capacity)
                    if a < 100:
                        self.assertEqual(classify(*args).result, "YES" if ok else "NO")
                        self.assertIs(decide(*args),ok)
                for k in (0,reader.capacity//3,reader.capacity-1):
                    x,y,w,h = reader.tile(k)
                    self.assertIn((w,h),(dims[2:],dims[2:][::-1]))
                    self.assertTrue(0<=x<=dims[0]-w and 0<=y<=dims[1]-h)

    def test_layer_records(self):
        args = EXACT[8]
        p = layers(*args)[2]
        self.assertTrue(rank_grids.verify(*args,p))
        self.assertEqual(p.tile(args[-1]),(141264633,539100,10584,10565))
        args = EXACT[9]
        word = layers(*args)[2]
        self.assertIsNotNone(lifted_schedule.read(*args,word))
        self.assertIsNone(lifted_schedule.read(*args,word+"0"))


if __name__ == "__main__":
    main()
