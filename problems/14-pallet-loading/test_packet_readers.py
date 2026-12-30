"""Original-input tests for the strip and residue readers."""

from dataclasses import asdict
from json import dumps
from unittest import TestCase, main

from additional_bounds import other_layers, packet_tests
from classify import classify
from effective import decide
from cyclic import Grid, verify_grids
from general_lanes import Plan, verify as verify_lane
from two_track_reader import Witness, verify, tile
from two_tracks import address
from packet_rounds import Short, Witness as RoundWitness
from round_loss import Board
from round_prices import prices
import exact_rounds
import marked_prices


class BoundaryTests(TestCase):
    def test_original(self):
        # Every pair of widths straddles a proved boundary.
        for W,H,a,b,n in (
            (138,30,7,9,65),
            (160418,5367,301,326,8774),
            (618,134,31,41,65),
            (57088,3031,141,151,8127),
            (262273,9005,305,321,24123),
            (84509,4910,161,169,15250),
            (25160,2847,121,129,4589),
            (76037,2015,205,239,3127),
            (57701,3264,193,209,4669),
            (4395743,39784,1261,1324,104746),
        ):
            for width,expected in ((W,True),(W-1,False)):
                args=width,H,a,b,n
                result=packet_tests(*args)
                self.assertIsNotNone(result,args)
                self.assertIs(result[0],expected,args)
                answer=classify(*args)
                self.assertEqual(answer.result,"YES" if expected else "NO",args)
                self.assertIs(decide(*args),expected,args)
                self.assertTrue(dumps(asdict(answer)))

    def test_totals(self):
        for W,H,a,b,n in (
            (12995,1563,41,87,5693),
            (2860598462502,411563,19,27438,2258328796832),
            (3156,469,16,53,1745),
            (141,37,6,7,123),
            (97,26,5,6,83),
            (1567,386,19,44,723),
            (776564,3835,127,279,84048),
        ):
            for count,expected in ((n,True),(n+1,False)):
                args=W,H,a,b,count
                answer=classify(*args)
                self.assertEqual(answer.result,"YES" if expected else "NO",args)
                self.assertIs(decide(*args),expected,args)
                self.assertTrue(dumps(asdict(answer)))
        self.assertIsNone(other_layers(600164476,14412626,3729,156659,1))

    def test_times(self):
        for args,expected in (
            ((173221086,357079,11535,11512,465797),False),
            ((204269043,372139,12013,12001,527277),True),
            ((2505687314,2253745,43369,43330,3005132),True),
            ((633546618,886300,21639,21608,1200902),True),
            ((554727066,857711,20941,20911,1086546),False),
        ):
            answer=classify(*args)
            self.assertEqual(answer.result,"YES" if expected else "NO",args)
            self.assertIs(decide(*args),expected,args)
            self.assertTrue(dumps(asdict(answer)))

    def test_two_tracks(self):
        for g in (1,7):
            W,H,a,b,n=262273*g+g-1,9005*g+g-1,305*g,321*g,24123
            for flip in (False,True):
                args=(H,W,b,a,n) if flip else (W,H,a,b,n)
                z=Witness(flip,3,1,43,20,19)
                self.assertTrue(verify(*args,z))
                self.assertFalse(verify(*args,z._replace(J=True)))
                self.assertFalse(verify(*args,z._replace(h=4)))
                self.assertFalse(verify(*args,tuple.__new__(Witness,())))
                self.assertFalse(verify(*args[:-1],n+1,z))
                boxes=[]
                k=0
                for i in range(43):
                    for j in range(29):
                        long,prior,e=address(3,1,43,i,j)
                        w,h,cols=(a,b,20) if long else (b,a,19)
                        x=i*19*b+e*g
                        y=j*a+prior*(b-a)
                        fixed=Grid(y//g,x//g,h//g,w//g,1,cols) if flip else Grid(
                            x//g,y//g,w//g,h//g,cols,1)
                        boxes.append(fixed)
                        subset=range(cols) if (g,flip)==(1,False) else (0,cols-1)
                        for r in subset:
                            expected=Grid(y,x+w*r,h,w,1,1) if flip else Grid(x+w*r,y,w,h,1,1)
                            self.assertEqual(tile(*args,z,k+r),expected)
                        k+=cols
                self.assertEqual(k,n)
                self.assertTrue(verify_grids(*args,boxes))
                with self.assertRaises(IndexError):
                    tile(*args,z,n)

    def test_unexpanded(self):
        J=2**402
        h=5*J-2
        t=129*J-52
        s,f=3*h+J,2*(3*h+J+1)-h
        q=f
        a=q+1
        b=a+1
        z=Witness(False,h,J,t,q+1,q)
        W=t*q*b+(16*t+42)//43
        H=f*a+s*b
        args=W,H,a,b,z.count
        self.assertTrue(verify(*args,z))
        for i in (0,z.count//3,z.count//2,z.count-1):
            r=tile(*args,z,i)
            self.assertTrue(verify_grids(W,H,a,b,1,[r]))
        self.assertFalse(verify(W-1,*args[1:],z))

    def test_strict_readers(self):
        args=(137,30,7,9,65)
        self.assertFalse(verify_lane(*args,object.__new__(Plan)))
        s=Short(Board(2,3,1,1,1,1,2))
        for x in (s,RoundWitness(False,s),prices(*args)):
            self.assertFalse(hasattr(x,"__dict__"))
        proof=marked_prices.find(*args)
        self.assertTrue(marked_prices.verify(*args,proof))
        self.assertFalse(marked_prices.verify(137,30,7,9,64,proof))
        plan=exact_rounds.recognize(*args)
        bits=exact_rounds.encode(*args,plan)
        self.assertEqual(plan,exact_rounds.read(*args,bits))
        self.assertIsNone(exact_rounds.read(*args,bits+"0"))


if __name__=="__main__":
    main()
