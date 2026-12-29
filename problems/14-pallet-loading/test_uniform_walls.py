"""Short deterministic tests for the five-input promises and the two-round dissection."""
from functools import lru_cache
from math import gcd
from random import Random
from unittest import TestCase, main

from cyclic import footprint
from pumping import C, classify as by_inverse
from uniform_walls import UNIFORM, classify, interval
from wall_banks import BankPlan


def exact(w,h,a,b):
    """Independent integer-placement check. May leave the first free cell empty."""
    masks = [[] for _ in range(w*h)]
    for p,q in set(((a,b),(b,a))):
        for i in range(w-p+1):
            for j in range(h-q+1):
                masks[j*w+i].append(sum(((1<<p)-1) << (k*w+i) for k in range(j,j+q)))

    @lru_cache(maxsize=None)
    def best(available):
        if not available:
            return 0
        index = (available & -available).bit_length()-1
        place = best(available ^ (1 << index))
        for t in masks[index]:
            if (available & t)==t:
                place = max(place,1+best(available^t))
        return place

    return best((1 << (w*h))-1)


class Tests(TestCase):
    def test_exact_controls(self):
        boards = yes = no = open_count = 0
        for w in range(1,8):
            for h in range(1,w+1):
                for a in range(1,6):
                    for b in range(a,6):
                        n = exact(w,h,a,b)
                        boards += 1
                        for i in (max(1,n),n+1):
                            for function in (classify,by_inverse):
                                ans = function(w,h,a,b,i)
                                if ans is None:
                                    open_count += 1
                                else:
                                    self.assertEqual(ans,i<=n)
                                    yes += int(ans)
                                    no += int(not ans)
        print("small independent boards",boards,"yes",yes,"no",no,"unknown",open_count,flush=True)

    def test_small_reduction(self):
        rng = Random(6381)
        n = 0
        for a in range(2,10):
            for b in range(a+1,20):
                if gcd(a,b)!=1:
                    continue
                p = a*b
                for _ in range(8):
                    w,h = 4*p+rng.randrange(p),2*p+rng.randrange(p)
                    star = footprint(w,h,a,b)
                    for K in (star,star+p):
                        if K==0:
                            continue
                        plan = BankPlan(w,h,a,b,K)
                        self.assertIsNone(plan.first)
                        self.assertLess(max(max(x,y) for c in plan.inputs.lists for x,y in c),p)
                        n += 1
        print("small-side reductions",n,flush=True)

    def test_true_promises(self):
        rng = Random(5005)
        count = last = near = 0
        for bits in (7,22,85,244,1024,4000):
            for _ in range(13):
                a = rng.getrandbits(bits) + 2
                b = rng.choice((a+1,2*a-1,a+int(a%2)+1,3*a+1,a*a+1))
                p = a*b
                inv = pow(a,-1,b)
                J = min(inv,b-inv)
                for i in range(3):
                    W = (UNIFORM if i<2 else C*J)*p+rng.randrange(p)
                    H = (UNIFORM if i<2 else C)*p+rng.randrange(p)
                    k = footprint(W,H,a,b)
                    n = (W*H-k)//p
                    g = rng.randrange(1,12)
                    walls = (W*g+rng.randrange(g),H*g+rng.randrange(g))
                    tiles = (b*g,a*g)
                    if i==2:
                        self.assertTrue(by_inverse(*walls,*tiles,n))
                        self.assertFalse(by_inverse(*walls,*tiles,n+1))
                        last += 1
                    else:
                        self.assertTrue(classify(*walls,*tiles,n-1))
                        self.assertFalse(classify(*walls,*tiles,n+1))
                        left,right = interval(*walls,*tiles)
                        self.assertEqual(right,n)
                        self.assertLessEqual(right-left,1)
                        near += int(right>left)
                    count += 1
        print("large shape checks",count,"inverse optima",last,"uncertain endpoints",near,flush=True)

    def test_raw_and_normalized_floor(self):
        p = 99
        W = UNIFORM*p + 1
        floor_after_reduction = W*W//p
        raw_floor = (2*W+1)**2 // (18*22)
        self.assertEqual(raw_floor-floor_after_reduction,UNIFORM)
        data = (2*W+1,2*W+1,18,22)
        self.assertIsNone(classify(*data,floor_after_reduction))
        self.assertTrue(classify(*data,floor_after_reduction-1))
        self.assertFalse(classify(*data,raw_floor))
        print("raw and reduced floors differ by",UNIFORM,flush=True)

    def test_lower(self):
        for k in (100,101,4900,10**50,10**200):
            a,b=4*k+1,4*k+5
            p = a*b
            from math import isqrt
            m = isqrt(k)//10
            w = m*p + k + b*((1-k)*pow(b,-1,a)%a)
            h = m*p + 1 + b*((k-1)*pow(b,-1,a)%a)
            self.assertEqual((w%a,h%a,w%b,h%b),(1,k,k,1))
            self.assertEqual(footprint(w,h,a,b),k)
            self.assertLess(w*h//p,(k-1)*k*(k+1))
            if m>=UNIFORM:
                self.assertEqual(interval(w,h,a,b),(w*h//p-1,w*h//p))
        print("five separated-column examples",flush=True)


if __name__ == "__main__":
    main(verbosity=2)
