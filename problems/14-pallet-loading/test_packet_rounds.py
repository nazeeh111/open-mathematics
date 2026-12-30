"""End-to-end tests of the packet round bounds and the original layout."""
from dataclasses import replace
from itertools import product
import unittest

from cyclic import Grid, verify_grids
from degree_profiles import finite_witness, verify_short
from packet_rounds import Short, Witness, decide, encode, read, thresholds, verify
from round_loss import Board, Plan, capacity, minimum, rotation_rate
from scale_facets import polygon


def geometry(args, w):
    """Compare every tile with its grid on small requests."""
    if not verify(*args,w) or read(*args,encode(*args,w))!=w:
        raise AssertionError("plan rejected")
    grids = []
    index = 0
    for i in range(w.plan.board.t):
        for block in w.plan.grids(i):
            g = block if type(block) is Grid else Grid(*block)
            if w.transpose:
                g = Grid(g.y,g.x,g.h,g.w,g.rows,g.columns)
            grids.append(g)
            for j in range(block_count := g.rows*g.columns):
                x,y = (divmod(j,g.rows) if w.transpose
                       else divmod(j,g.columns)[::-1])
                expected = Grid(g.x+x*g.w,g.y+y*g.h,g.w,g.h,1,1)
                if w.tile(index+j)!=expected:
                    raise AssertionError((index,j,w,expected))
            index += block_count
    if index!=w.count or not verify_grids(*args,grids):
        raise AssertionError("bad geometry or count")


class PacketRounds(unittest.TestCase):
    def test_last_tile(self):
        for W,H,a,b in ((137,30,7,9),(617,134,31,41)):
            failed = W,H,a,b,65
            case = thresholds(*failed)[0]
            self.assertEqual((case.passing,case.necessary,case.sufficient),
                             (W,W+1,W+1))
            self.assertEqual(polygon(*failed[:4]).orientations(65),(45,45))
            self.assertFalse(decide(*failed).fits)
            self.assertTrue(verify_short(*failed,45,(30,20)))
            self.assertFalse(verify_short(*failed,45,(0,0)))
            for x in (W,W+1):
                n = 64+(x==W+1)
                for args in ((x,H,a,b,n),(3*H+2,3*x+1,3*b,3*a,n)):
                    d = decide(*args)
                    self.assertTrue(d.fits)
                    geometry(args,d.witness)
                    with self.assertRaises(IndexError):
                        d.witness.tile(n)

    def test_height_and_score_limits(self):
        # H=20 is greater than 2*5+8 by only two, yet now four 5s fit.
        # A similarly essential guard prevents a larger row score.
        for args in ((19,12,3,5,14),(24,20,5,8,11),(4404,64,21,22,610),(339,22,7,8,133)):
            d = decide(*args)
            self.assertTrue(d is None or d.fits)
        self.assertTrue(verify_grids(24,20,5,8,11,[Grid(0,0,8,5,3,4)]))
        self.assertTrue(verify_grids(19,12,3,5,14,[Grid(0,0,3,5,3,2),Grid(9,0,5,3,2,4)]))
        for h in (18,19):
            self.assertFalse(decide(24,h,5,8,11).fits)
            self.assertTrue(decide(25,h,5,8,11).fits)

    def test_short_is_wide(self):
        for s in (1,2):
            H,n = 3*14+s*17,4*(3*5+s*6)
            self.assertFalse(decide(338,H,14,17,n).fits)
            args = 339,H,14,17,n
            d = decide(*args)
            self.assertTrue(d.fits)
            self.assertIs(type(d.witness.plan),Short)
            geometry(args,d.witness)
        for f,s in product(range(1,6),repeat=2):
            P = Board(3,5,2,2,f,s,4)
            plan = Short(P)
            geometry((plan.width(),P.H,P.a,P.b,P.N),Witness(False,plan))

    def test_rotations(self):
        for s in range(1,12):
            a,b = s+2,s+3
            for f in range(0,3*s+5):
                H = f*a+s*b
                starts = sorted({j*a for j in range(f+1)} |
                                {H-j*b for j in range(1,s)})
                for d in (1,2,3,9):
                    end,used = 0,0
                    for h in range(d):
                        for y in starts:
                            z = h*H+y
                            if end<=z and z+s*b<=d*H:
                                end,used = z+s*b,used+1
                    self.assertEqual(capacity(s,f,d),used)
                    self.assertLessEqual(minimum(s,f,used),d)
                    self.assertGreater(minimum(s,f,used+1),d)
        self.assertEqual(rotation_rate(4,9),(2,2,3))

    def test_large_gaps(self):
        for j in (1,4,2**513+5):
            s,c = 2*j+3,j+1
            f = (c-1)*(s+1)+1
            t = c*(c*(s+1)+1)*j
            q = f
            D = (c*(s+1)+1)*j
            P = Board(q*D+1,(q+1)*D+1,q+1,q,f,s,t)
            W,H,N = P.W0+D,P.H,P.N
            z = thresholds(W,H,P.a,P.b,N)[0]
            self.assertEqual((z.passing,z.necessary,z.sufficient),(W-j,W,W))
            self.assertFalse(decide(W-1,H,P.b,P.a,N).fits)
            for width,n in ((W,N),(W-j,N-1)):
                args = (width,H,P.a,P.b,n)
                w = decide(*args).witness
                self.assertTrue(verify(*args,w))
                bits = encode(*args,w)
                self.assertEqual(len(bits),2+10*max(args).bit_length())
                self.assertEqual(read(*args,bits),w)
                for i in (0,n//7,n//2,n-1):
                    self.assertTrue(verify_grids(*args[:4],1,[w.tile(i)]))
                self.assertFalse(verify(*args[:4],n+1,w))
            if j<5:
                split = f*q*t
                args = (W-j,H,P.a,P.b,N,split)
                code = finite_witness(*args,short=True)
                self.assertTrue(verify_short(*args,code))

    def test_ties_and_upper_bounds(self):
        for args in ((12,10,3,4,10),(6,7,2,3,7),(30,37,10,15,7)):
            W,H,a,b,n = args
            d = decide(*args)
            self.assertTrue(d.fits)
            self.assertTrue(any(z.step==0 for z in thresholds(*args)))
            geometry(args,d.witness)
            self.assertFalse(decide(W-1,H,a,b,n).fits)
        for args in ((138,30,7,9,66),(193,74,7,8,255),(253,101,8,9,355)):
            d = decide(*args)
            self.assertFalse(d.fits)
            self.assertLess(d.upper,args[-1])

    def test_binary_input(self):
        for args in ((137,30,7,9,64),(138,30,7,9,65),(339,76,14,17,108),
                     (12,10,3,4,10),(30,138,9,7,65)):
            w = decide(*args).witness
            bits = encode(*args,w)
            self.assertEqual(len(bits),2+10*max(args).bit_length())
            self.assertEqual(read(*args,bits),w)
            self.assertIsNone(read(*args[:4],args[4]+1,bits))
            for bad in (None,False,bits[:-1],"0"+bits,bits+"1",bits.encode(),
                        "0"*len(bits),"1"*len(bits),bits[:3]+"!"+bits[4:]):
                self.assertIsNone(read(*args,bad))
            for j,symbol in enumerate(bits):
                altered = bits[:j]+str(1-int(symbol))+bits[j+1:]
                other = read(*args,altered)
                if other is not None:
                    geometry(args,other)
                    self.assertEqual(encode(*args,other),altered)
        w = decide(137,30,7,9,64).witness
        with self.assertRaises(ValueError):
            encode(137,30,7,9,65,w)

    def test_malformed(self):
        args = (137,30,7,9,64)
        w = decide(*args).witness
        z = w.plan
        self.assertIs(type(z),Plan)
        self.assertTrue(verify(*args,w))
        corrupt = [None,(),replace(w,transpose=0),replace(w,plan=None),
                   replace(w,plan=tuple.__new__(Plan, ())),
                   replace(w,plan=z._replace(board=tuple.__new__(Board, ())))]
        for bad in (z._replace(d=0),z._replace(d=10**6),z._replace(loss=False),
                    z._replace(loss=0),z._replace(spare=1),
                    z._replace(board=z.board._replace(q=True))):
            corrupt.append(replace(w,plan=bad))
        for bad in corrupt:
            self.assertFalse(verify(*args,bad))
        self.assertRaises(ValueError,decide,137,30,7,9,False)


if __name__ == "__main__":
    unittest.main()
