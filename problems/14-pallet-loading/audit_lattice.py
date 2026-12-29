"""Independent coverage of the weighted lattice and stable pairing."""
from math import gcd, isqrt
from random import Random
from unittest import TestCase, main

from cyclic import footprint
from lattice_pairs import basis, StablePair
from audit_pumping import partition
from uniform_walls import classify, interval, UNIFORM
from wall_banks import BankPlan


def checked_pair(base, x, y, u, v):
    t = StablePair(base, (x, y), (u, v))
    for i, owner in enumerate(t.ledgers):
        assert partition(owner.original, [r[i] for r in t.pairs])
    packets = arrays = big = 0
    p, a, b = base.a*base.b, base.a, base.b
    for first, second, z in t.pairs:
        if z is not None:
            arrays += 1
            assert z.width*z.height - z.area_covered == z.waste == first.w*first.h
            big += int(max(z.width,z.height) >= p)
            for i,j in ((0,0), (z.R-1,z.T), (z.R+z.T-1,0)):
                g = z.grid_at(i,j,a,b)
                assert 0 <= g.x and g.x + g.w*g.columns <= z.width
                assert 0 <= g.y and g.y + g.h*g.rows <= z.height
        else:
            assert first.w == second.w and first.h == second.h
        assert first.w*first.h == second.w*second.h
        packets += first.w*first.h
    assert packets == x*y + 10*(30000*base.D)**2
    return (len(t.pairs), arrays, big, t.next_box-1, max(o.maximum for o in t.ledgers),
            max(o.depth for o in t.ledgers))


class Audit(TestCase):
    def test_basis(self):
        rng = Random(12201)
        directions = [0, 0]
        tested = pivots = 0
        for D in list(range(1,65)) + [2**i + s for i in (12, 28, 70, 170) for s in (0,-1,1)]:
            a = 30001*D + 1
            for b in (a+1, 2*a-1, a*a+1, 2*a+3, rng.randrange(a+1,10*a)):
                if gcd(a,b) != 1:
                    continue
                v = basis(a,b,D)
                directions[int(v.eps>0)] += 1
                tested += 1
                assert abs(v.det) == a and min(v.d + v.z + v.L)>0
                assert v.d[0]**2 <= D and v.z[0]*(isqrt(D)+1) <= a
                assert max(v.d) < a
                for x in (1, D, rng.randint(1,D)):
                    r = v.lift(x)
                    assert sum(q*w for q,w in zip(r,v.d)) == x
                    y = rng.randint(1,D)
                    s = v.lift(y)
                    P = [[r[i]*s[j]-s[i]*r[j] for j in (0,1)] for i in (0,1)]
                    v.null_terms(P)
                    pivots += 1
        print("lattices", tested, "negative and positive signs", directions, "matrix checks", pivots, flush=True)

    def test_reading_examples(self):
        v = basis(120005,180006,4)
        self.assertEqual((v.d[0],v.z[0]),(1,40001))
        self.assertEqual(v.z[0],v.a//(isqrt(v.D)+1))
        v = basis(240001,240012,8)
        self.assertEqual((v.eps,v.d,v.z),(-1,(2,5),(65455,43637)))
        self.assertEqual((v.lift(1),v.lift(3)),((3,-1),(4,-1)))
        self.assertEqual(v.null_terms([[0,1],[-1,0]]),((-2,1),(2,-1)))
        result=checked_pair(v,1,3,3,1)
        self.assertEqual(result[3],10)
        print("inclusive endpoint and ten-box example",result,flush=True)

    def test_pairs(self):
        rng = Random(200703)
        calls = count = z = oversize = use = peak = depth = 0
        for bits in (1, 4, 8, 15, 25, 45, 75, 120):
            D = max(1, rng.getrandbits(bits))
            a = 30001*D + 17
            for b in (a+1, 2*a-1, a*a+1, a+2, rng.randrange(a+1,10*a)):
                if gcd(a,b) != 1:
                    continue
                base = basis(a,b,D)
                for j in range(3):
                    if j == 0:
                        x,y,u,v = 1,D,D,1
                    else:
                        r,s = rng.randint(1,isqrt(D)),rng.randint(1,isqrt(D))
                        d,e = rng.randint(1,D//max(r,s)),rng.randint(1,D//max(r,s))
                        x,y,u,v = r*d,s*e,s*d,r*e
                    n, cells, big, used, maxitems, maxdepth = checked_pair(base,x,y,u,v)
                    calls += 1
                    count += n
                    z += cells
                    oversize += big
                    use = max(use, used)
                    peak = max(peak, maxitems)
                    depth = max(depth, maxdepth)
        print("stable pairs", calls, "issued", count, "arrays", z, "beyond one period", oversize,
              "maximum fillers", use, "items", peak, "inherited depth", depth, flush=True)

    def test_bounds(self):
        rng = Random(941)
        full = close = checks = 0
        for bits in (8, 22, 66, 155, 320, 750):
            for _ in range(80):
                a = max(9,rng.getrandbits(bits))
                b = rng.choice((a+1, 2*a-1, a*a+1, (a+1)*a-1, rng.randrange(a+1,2*a)))
                if gcd(a,b) != 1:
                    continue
                p = a*b
                W, H = UNIFORM*p + rng.randrange(p), UNIFORM*p + rng.randrange(p)
                k = footprint(W,H,a,b)
                n = (W*H-k)//p
                lo, hi = interval(W,H,a,b)
                assert hi == n and hi-lo in (0,1) and classify(W,H,a,b,lo)
                assert classify(7*H+3,7*W+1,7*b,7*a,lo) and not classify(W,H,a,b,n+1)
                full += int(hi==lo)
                close += int(hi>lo)
                for K in (k, k+p):
                    if not K:
                        continue
                    plan = BankPlan(W,H,a,b,K)
                    X,Y,S = plan.inputs.X, plan.inputs.Y, plan.inputs.S
                    B = (p+K-1)//K
                    assert X*Y <= 16*B*S and X <= 128*B*Y
                    if S < 4096*X:
                        assert plan.first is None
                        continue
                    M,N,D = plan.M,plan.N,plan.D
                    assert M < 2**30 * B * D
                    if D>1:
                        assert 30000*D <= a and N//D >= 2**20-1
                        slots = (32*M//(120000*D))*(32*N//(120000*D))
                        assert slots == plan.slots and slots >= 22754 >= plan.request_limit
                    else:
                        assert not plan.request_limit
                    checks += 1
        print("universal intervals", full+close, "exact", full,"one open count",close,
              "receiver budgets", checks,flush=True)


if __name__ == "__main__":
    main(verbosity=2)
