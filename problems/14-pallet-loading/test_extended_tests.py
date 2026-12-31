"""Exercise every new decision from the original five integers."""
from dataclasses import asdict
from json import dumps
from pathlib import Path
from subprocess import check_output
from unittest import TestCase, main
import sys

from classify import classify
from extended_tests import extended
from signed_strip import Pallet, parameters
from two_mixed import solve


class TestExtensions(TestCase):
    def test_readers(self):
        cases = (
            ((88000025,88000038,4,11,176000126000021),True),
            ((10010068,10010080,11,13,700710360037),True),
            ((92000011,92000011,2,23,184000044000001),False),
            ((463,404,11,13,1308),True),
            ((625,556,13,15,1782),False),
            ((625,556,13,15,1781),True),
            ((521,856,13,15,2287),True),
            ((676,1123,15,17,2977),False),
            ((13025,13065,44,47,82288),True),
            ((56,58,9,10,36),True),
            ((166,164,7,9,432),True),
            ((321453928804709,321453929596603,791897,791902,164777283824107528),False),
            ((1255993508575,1255993509479,271802,271805,21353285183832),False),
        )
        for (W,H,a,b,n),want in cases:
            for args in ((W,H,a,b,n),(5*H+1,5*W+3,5*b,5*a,n)):
                result = extended(*args)
                self.assertIsNotNone(result,args)
                self.assertIs(result[0],want,args)
                dumps(result)
            shared = classify(W,H,a,b,n)
            self.assertEqual(shared.result, "YES" if want else "NO", (W,H,a,b,n))
            dumps(asdict(shared))

    def test_signed_large(self):
        a=10**2200+1
        W,H=parameters(a,1,2,3)
        n=W*H//(a*(a+2))
        layout=Pallet(W,H,a,a+2)
        self.assertTrue(layout.fits(n))
        args=[bin(x) for x in (W,H,a,a+2,n)]
        cmd=[sys.executable,"-B",str(Path(__file__).with_name("signed_strip.py")),
             *args,"--index",hex(n-1),"--binary-output"]
        label,*fields=check_output(cmd,text=True).split()
        self.assertEqual(label,"fits")
        self.assertEqual(tuple(int(x,2) for x in fields),layout.tile(n-1))

    def test_two_class_signs(self):
        for board,count in (((22,23,4,7),18),((13,14,5,4),9)):
            ok,layout=solve(*board)
            self.assertTrue(ok)
            self.assertEqual(layout.count,count)
        W=56+90*(2**45+1)
        with self.assertRaises(ValueError):
            solve(W,58,9,10,signs=(1.,1.))
        with self.assertRaises(ValueError):
            solve(W,58,9,10,signs=(True,True))

    def test_unknown(self):
        self.assertIsNone(extended(100,100,11,13,65))
        W,H=parameters(31,18,3,3)
        n=W*H//(31*33)
        self.assertIsNone(Pallet(W,H,31,33).fits(n))
        self.assertIsNot(Pallet(W,H,31,33).fits(n-1),False)


if __name__=="__main__":
    main()
