"""Actual array-box packing checks, malformed certificates and binary tile ranks."""
from dataclasses import dataclass, replace
from itertools import product
from math import gcd
from random import Random
from unittest import TestCase, main

from array_boxes import Array, ArrayBox, Grid, Reader, verify
from pumping_program import Program, ArrayStep
from panel_replay import replay


def literal_tiles(z):
    """Read the small 4 by 3 fixtures by adding widths and heights directly."""
    word = [True]*z.T + [False]*z.R
    top = [0]*len(word)
    groups = {True: [], False: []}
    for j in range(len(word)):
        left = 0
        for i in range(len(word)):
            letter = (i+j) % len(word)
            one = word[letter]
            W,H,w,h = (z.N,z.C,4,3) if one else (z.D,z.M,3,4)
            tiles = [(left+x,top[i]+y,w,h)
                     for y in range(0,H,h) for x in range(0,W,w)]
            groups[one].append((j,letter,tiles))
            left += W
            top[i] += H
        assert left == z.width
    assert top == [z.height]*len(word)
    return [tile for one in (True,False)
            for _,_,tiles in sorted(groups[one]) for tile in tiles]


@dataclass(frozen=True)
class Compressed:
    array: Array

    @property
    def residues(self):
        z = self.array
        return z.width,z.height

    def draw(self,out,X,Y):
        p = out.plan.a*out.plan.b
        w,h = self.residues
        out.rectangle(X,Y,p+w,p)
        out.rectangle(X+p+w,Y,p,p+h)
        out.rectangle(X+p,Y+p+h,p+w,p)
        out.rectangle(X,Y+p,p,p+h)
        y = out.plan.H-Y-p-h if out.turned else Y+p
        out.plan.arrays.append(ArrayBox(X+p,y,self.array))

    def transpose(self):
        z = self.array
        return Compressed(Array(z.T,z.R,z.M,z.C,z.N,z.D))


class Audit(TestCase):
    def test_two_units(self):
        # Corollary 2.3 with units d=3, e=1 and tile order 2,3.
        # The multipliers are positive integers, even when d divides N and E.
        cases = total = 0
        for r,s,t,w in product(range(1,5),repeat=4):
            if r*s != t*w:
                continue
            g,h = gcd(r,t),gcd(s,w)
            z = Array(r//g,t//g,6*g,3*g,4*h,3*h)
            X,Y = 3*r+6*t,3*s+4*w
            self.assertEqual((z.width,z.height,z.waste),(X,Y,3*r*s))
            self.assertEqual(((X+3*r)%2,(Y+s)%2,(X-3*t)%3,(Y-w)%3),(0,0,0,0))
            n,rem = divmod(X*Y-3*r*s,6)
            self.assertEqual(rem,0)
            read = Reader(X,Y,3,2,n,[ArrayBox(0,0,z)])
            free = set(product(range(X),range(Y)))
            for i in range(n):
                x,y,u,v = read.tile_at(i)
                self.assertIn((u,v),((2,3),(3,2)))
                for cell in product(range(x,x+u),range(y,y+v)):
                    free.remove(cell)
            self.assertEqual(len(free),3*r*s)
            cases += 1
            total += n
        print("two-unit integer cases",cases,"tiles",total,flush=True)

    def test_literal(self):
        count = cells = 0
        for r in range(1,6):
            for t in range(1,7):
                for d,e in ((1,1),(2,3)):
                    z = Array(r,t,4*d,3*d,4*e,3*e)
                    n = z.area_covered//12
                    rows = (Grid(0,0,3,4,1,z.height//4),ArrayBox(3,0,z))
                    args = ((z.width+3)*7+5,z.height*7+3,28,21,n+z.height//4)
                    reader = Reader(*args,rows)
                    expected = [(0,4*j,3,4) for j in range(z.height//4)]
                    expected += [(3+x,y,w,h) for x,y,w,h in literal_tiles(z)]
                    self.assertEqual(reader.available,len(expected))
                    self.assertEqual(reader.available,args[-1])
                    got = set()
                    for i, tile in enumerate(expected):
                        a,b,w,h = reader.tile_at(i)
                        self.assertEqual((a,b,w,h),tuple(7*q for q in tile))
                        self.assertIn((w,h),((28,21),(21,28)))
                        self.assertTrue(a+w<=args[0] and b+h<=args[1])
                        for x in range(a//7,(a+w)//7):
                            for y in range(b//7,(b+h)//7):
                                self.assertNotIn((x,y),got)
                                got.add((x,y))
                    self.assertEqual(len(got),args[-1]*12)
                    self.assertFalse(verify(*args,rows+(rows[-1],)))
                    self.assertFalse(verify(*args,(rows[0],ArrayBox(3,0,replace(z,R=True)))))
                    self.assertFalse(verify(*args,(rows[0],ArrayBox(2,0,z))))
                    self.assertFalse(verify(*args,(rows[0],ArrayBox(4,0,z))))
                    self.assertFalse(verify(*args,(rows[0],ArrayBox(3,0,replace(z,N=5)))))
                    self.assertFalse(verify(*args[:-1],args[-1]+1,rows))
                    for bad in (args[-1],-1,True):
                        with self.assertRaises(IndexError):
                            reader.tile_at(bad)
                    prefix = Reader(*args[:-1],args[-1]-1,rows)
                    self.assertEqual(prefix.tile_at(prefix.n-1),reader.tile_at(prefix.n-1))
                    with self.assertRaises(IndexError):
                        prefix.tile_at(prefix.n)
                    count += 1
                    cells += args[-1]
        print("literal certificates",count,"exact original-unit ranks",cells,
              "invalid variants",6*count,"shorter requests",count,flush=True)

    def test_strict_parameters(self):
        # A zero difference is outside the certificate syntax of Lemma 2.2,
        # even though two such common lengths can describe a full tiling.
        for z in (Array(1,1,12,12,4,3),Array(1,1,4,3,12,12)):
            assert z.waste==0 and z.area_covered==z.width*z.height
            args=(z.width,z.height,3,4,z.area_covered//12)
            self.assertFalse(verify(*args,[ArrayBox(0,0,z)]))
        print("zero-difference array records excluded",2,flush=True)

    def test_binary(self):
        rng = Random(26)
        calls = 0
        for bits in (64,200,512,1400):
            r,t,d,e = [rng.getrandbits(bits)+1 for _ in range(4)]
            z = Array(r,t,4*d,3*d,4*e,3*e)
            n = z.area_covered//12
            read = Reader(z.width,z.height,3,4,n,[ArrayBox(0,0,z)])
            boundary =(r+t)*t*d*e
            for i in (0,n-1,boundary-1,boundary,n//2,rng.randrange(n)):
                x,y,w,h = read.tile_at(i)
                self.assertEqual((w,h),(4,3) if i<boundary else (3,4))
                self.assertTrue(0<=x<x+w<=z.width and 0<=y<y+h<=z.height)
                calls += 1
        print("large ranks",calls,"max count bits",n.bit_length(),flush=True)

    def test_panel(self):
        checks = arrays = boxes = 0
        for a in (5,17,1000003):
            b,p=a+1,a*(a+1)
            W = 4*10**23*p + 2 + a*((-3)%b*pow(a,-1,b)%b)
            H =   10**23*p + 1 + a*((-3)%b*pow(a,-1,b)%b)
            t = Program(W,H,a,b).finite()
            self.assertEqual(t.k,2)
            t.arrays=[]
            t.steps = tuple(replace(s,local=Compressed(s.local.array))
                            if type(s) is ArrayStep else s for s in t.steps)
            out = replay(t)
            records = out.grids+t.arrays
            n = (W*H-2)//p
            r = Reader(W,H,a,b,n,records)
            self.assertEqual(r.available,n)
            self.assertFalse(verify(W,H,a,b,n+1,records))
            self.assertTrue(t.arrays)
            for i in (0,1,n-1,n//2,n-2,n-3):
                x,y,u,v=r.tile_at(i)
                self.assertTrue(0<=x<x+u<=W and 0<=y<y+v<=H)
                checks += 1
            arrays += len(t.arrays)
            boxes += len(records)
        print("three panel layouts",boxes,"boxes",arrays,"arrays","tile ranks",checks,flush=True)


if __name__ == '__main__':
    main(verbosity=2)
