import unittest

from cyclic import Grid, verify_grids
from sample_peaks import projection


def profiles(W,H,m,e):
    # Direct enumeration of line capacities for tiny tests.
    q,r = divmod(W,m)
    k,l = divmod(H,m)

    def exact(z,t):
        a = [0]
        for _ in range(t):
            b = {}
            for j in range(z//e+1):
                for i,x in enumerate(a):
                    b[i+j] = max(b.get(i+j,-1),x+(z-e*j)//m)
            a = [b[j] for j in range(len(b))]
        return a

    fx = (exact(H,q),exact(H,q+1))
    fy = (exact(W,k),exact(W,k+1))
    def test(X,Y):
        if X>=len(fx[0]) or Y>=len(fy[0]):
            return False
        a,b = fx[0][X],fx[1][X]
        c,d = fy[0][Y],fy[1][Y]
        for u in range(a+1):
            for v in range(b+1 if r else 1):
                if (m-r)*u+r*v<Y*e:
                    continue
                w = min(c,q*k-u,(q+1)*k-v)
                z = min(d,q*(k+1)-u,(q+1)*(k+1)-v)
                if w>=0 and z>=0 and (m-l)*w+l*z>=X*e:
                    return True
        return False
    return test


class PeakTests(unittest.TestCase):
    def test_direct(self):
        for a,b in ((2,3),(2,5),(3,4),(4,5),(4,7)):
            walls = [u for u in range(b,3*b+2)
                     if any((u-i*b)%a==0 for i in range(u//b+1))]
            for H in walls:
                for W in walls:
                    q = profiles(W,H,b,a)
                    r = profiles(W,H,a,b)
                    for n in {1,W*H//(a*b),max(1,W*H//(a*b)-1)}:
                        z = projection(W,H,a,b,n)
                        expected = [q(x,n-x) and r(n-x,x) for x in range(n+1)]
                        self.assertEqual([z.fits(x) for x in range(n+1)],
                                         expected,(W,H,a,b,n))
                        self.assertEqual(z.excluded(None),not any(expected))

    def test_family(self):
        for j in [0,1,13,2**256+1234]:
            args=(105+84*j,45,7,12)
            n=55+45*j
            self.assertTrue(projection(*args,n+1).excluded())
            self.assertTrue(projection(*args,n).fits(27+21*j))
            big=projection(451,10*args[0]+5,120,70,n+1)
            self.assertTrue(big.excluded())
            gs=[Grid(0,0,7,12,8,2),Grid(57,0,12,7,4,3),
                Grid(63,21,7,12,6,2),Grid(0,24,12,7,5,3)]
            if j:
                gs += [Grid(105,0,12,7,7*j,3),Grid(105,21,7,12,12*j,2)]
            self.assertTrue(verify_grids(*args,n,gs))

    def test_bad_and_large(self):
        self.assertTrue(projection(47,30,4,9,39).excluded())
        self.assertTrue(projection(13,7,2,5,9).excluded())
        self.assertIsNone(projection(2**700,2**600,7,12,2**1000).excluded())
        self.assertTrue(projection(4,4,4,4,2).excluded())
        self.assertTrue(projection(4,3,3,4,1).fits(1))
        self.assertFalse(projection(4,3,3,4,1).fits(0))
        self.assertFalse(projection(4,4,4,4,1).fits(False))
        with self.assertRaises(ValueError):
            projection(4,4,4,4,0)
        with self.assertRaises(ValueError):
            projection(5,5,2,3,5).excluded(-1)

    def test_incomplete(self):
        # The sample conditions can pass at an impossible count.
        z = projection(49512,124,5,11,111627)
        self.assertTrue(z.fits(22560))

    def test_all_shapes(self):
        # Direct integral profiles in order (items of the sampled length,
        # items of the other length). These profiles sum to the indicated peaks.
        def pair(m,e,X,Q,U,W,parts):
            self.assertEqual(sum(k for k,_,_ in parts),Q)
            self.assertEqual(sum(k*x for k,x,_ in parts),X)
            self.assertEqual(sum(k*y for k,_,y in parts),U)
            self.assertTrue(all(e*x+m*y<=W for _,x,y in parts))
        c = [(4496,5,9),(5,16,4)]
        d = [(8,8094,822),(3,8105,817)]
        pair(11,5,22560,4501,40484,124,c)
        pair(11,5,22560,4502,40495,124,c+[(1,0,11)])
        pair(11,5,89067,11,9027,49512,d)
        pair(11,5,89067,12,13528,49512,d+[(1,0,4501)])
        pair(5,11,89067,9902,49622,124,[(9891,9,5),(10,4,16),(1,8,7)])
        pair(5,11,89067,9903,49647,124,[(9891,9,5),(12,4,16)])
        pair(5,11,22560,24,188025,49512,
             [(14,942,7830),(9,937,7841),(1,939,7836)])
        pair(5,11,22560,25,197928,49512,[(23,902,7918),(2,907,7907)])

if __name__=="__main__":
    unittest.main()
