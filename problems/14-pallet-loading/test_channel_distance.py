"""Physical examples and edge checks for channel_distance.py."""
from dataclasses import replace
import unittest

from channel_distance import Channel, Phase, Reader, Spec, Weave, verify
from cyclic import Grid


def opening(a=3, periods=2, transpose=False):
    if type(a) is not int or a < 3 or type(periods) is not int or periods < 2:
        raise ValueError
    b = 2*a-1
    w, h = periods*a*b+a, 4*a+b
    n = periods*h+3
    extra = tuple(Grid(x,y,a,b,1,1) for x in (0,w-a) for y in (0,h-b))
    plan = Spec((Phase(2,0),Phase(2,b-a)),(Phase(1,0),),
                (Weave(4,1),),(Weave(0,1),Weave(4,0),),
                w-2*a-1,a,transpose,extra)
    return ((h,w,a,b,n) if transpose else (w,h,a,b,n)),plan


def worst(a, b, u, v):
    """The requested full interval, with margins long enough for its stubs."""
    p = a*b
    d = p+(u-1)*(p-a)+(v-1)*(p-b)
    plan = Spec((Phase(u,a*(1-u)%b,a),),(Phase(v,0,(-b)%a),),
                (Weave(u,v),),(Weave(0,v),Weave(u,0)),d,b-1)
    return (d+2*b-1,u*a+v*b,a,b),plan


def literal(data, reader):
    W,H,a,b = data[:4]
    covered = set()
    for i in range(reader.count):
        t = reader.tile_at(i)
        assert (t.w,t.h) in ((a,b),(b,a))
        assert t.columns == t.rows == 1
        assert 0 <= t.x <= W-t.w and 0 <= t.y <= H-t.h
        for x in range(t.x,t.x+t.w):
            for y in range(t.y,t.y+t.h):
                assert (x,y) not in covered
                covered.add((x,y))
    return covered


class ChannelTests(unittest.TestCase):
    def test_opening(self):
        for a in (3,4,5):
            for t in (2,3):
                for swap in (False,True):
                    data, plan = opening(a,t,swap)
                    W,H,u,v,n = data
                    self.assertEqual(W*H-n*u*v,2*a)
                    self.assertTrue(verify(*data,plan))
                    self.assertFalse(verify(*data[:-1],n+1,plan))
                    rd = Reader(*data[:-1],plan)
                    self.assertEqual(rd.count,n)
                    self.assertEqual(rd.channel.minimum,u*v)
                    self.assertEqual([rd.channel.cut(i,0) for i in range(4)],
                                     [u*v,u*v,u*v-a,u*v-a])
                    cells = literal(data,rd)
                    gaps = {(x,2*a-1) for x in range(a)}
                    gaps.update((x,4*a-1) for x in range(t*a*v,t*a*v+a))
                    if swap:
                        gaps = {(y,x) for x,y in gaps}
                    self.assertEqual(cells|gaps,{(x,y) for x in range(W) for y in range(H)})
                    self.assertFalse(cells&gaps)

    def test_shortest(self):
        data, plan = worst(2,3,4,3)
        r = Reader(*data,plan)
        self.assertEqual(r.channel.minimum,24)
        self.assertEqual(r.count,75)
        self.assertFalse(verify(*data,1,replace(plan,distance=23)))
        self.assertTrue(verify(*data,r.count,plan))
        cells = literal(data,r)
        self.assertTrue(all((x,y) in cells for x in range(2,27) for y in range(17)))
        for i in range(4):
            for j in range(3):
                self.assertEqual(r.channel.cut(i,j),6+4*(3-i)+3*j)

    def test_straight(self):
        for rows in ((Phase(1,2),), (Phase(1,0),)):
            c = Channel(2,3,rows,(),(Weave(1,0),),(Weave(1,0),))
            self.assertEqual(c.minimum,0)
            self.assertEqual(c.origins(0),1)
            self.assertRaises(IndexError,c.cut,0,0)
            self.assertRaises(IndexError,c.tile_at,0,1)
            self.assertRaises(IndexError,c.tile_at,0,False)

    def test_rejections(self):
        data,plan = opening()
        bad = [None,(),object.__new__(Spec),replace(plan,transpose=1),
               replace(plan,offset=2),replace(plan,offset=4),
               replace(plan,distance=-1),replace(plan,rows_b=()),
               replace(plan,rows_a=(Phase(4,5),)),replace(plan,left=(Weave(4,1,0),)),
               replace(plan,rows_a=(object.__new__(Phase),)),
               replace(plan,outside=plan.outside+(plan.outside[-1],)),
               replace(plan,outside=(Grid(3,1,3,5,1,1),)),
               replace(plan,outside=(Grid(0,5,3,5,1,1),)),
               replace(plan,outside=(Grid(30,8,3,5,1,1),)),
               replace(plan,outside=(Grid(30,16,3,5,1,1),))]
        for obj in bad:
            self.assertFalse(verify(*data[:-1],1,obj),obj)
        for bad_n in (-1,0,True,[],1.5):
            self.assertFalse(verify(*data[:-1],bad_n,plan))
        self.assertRaises(ValueError,Channel,2,3,(Phase(2,2),Phase(1,2)),(),
                          (Weave(3,0),),(Weave(3,0),))
        self.assertRaises(ValueError,Channel,2,3,(Phase(6,0,1),),(Phase(6,0,1),),
                          (Weave(2,2,3),),(Weave(3,3,2),))

    def test_physical_units(self):
        g = 2**321+21
        for swap in (False,True):
            data,plan = opening(transpose=swap)
            W,H,a,b,n = data
            raw = (W*g+2,H*g+g-1,b*g,a*g,n)
            r = Reader(*data[:-1],plan)
            s = Reader(*raw[:-1],plan)
            self.assertTrue(verify(*raw,plan))
            for i in range(n):
                x,y = r.tile_at(i),s.tile_at(i)
                self.assertEqual((g*x.x,g*x.y,g*x.w,g*x.h),(y.x,y.y,y.w,y.h))

    def test_huge_counts(self):
        a = 2**353+7
        data,plan = opening(a,2**521)
        self.assertTrue(verify(*data,plan))
        r = Reader(*data[:-1],plan)
        for i in (0,1,r.count//2,r.count-1):
            t = r.tile_at(i)
            self.assertIn((t.w,t.h),(data[2:4],data[3:1:-1]))
            self.assertTrue(0 <= t.x <= data[0]-t.w and 0 <= t.y <= data[1]-t.h)

    def test_long_progressions(self):
        a = 2**102+1
        u,v = a-1,a-2
        data,plan = worst(a,a+1,u,v)
        r = Reader(*data,plan)
        self.assertEqual(r.channel.minimum,plan.distance)
        self.assertEqual(r.channel.cut(0,v-1),plan.distance)
        self.assertTrue(verify(*data,r.count,plan))
        x = r.tile_at(r.count//2)
        self.assertTrue(0 <= x.x <= data[0]-x.w and 0 <= x.y <= data[1]-x.h)


if __name__=='__main__':
    unittest.main()
