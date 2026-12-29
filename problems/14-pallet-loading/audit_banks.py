"""Independent tests of the two rounds of strip cuts in uniform-walls.tex."""
from math import gcd
from random import Random
from unittest import TestCase, main

from cyclic import footprint
from pumping import rounded
from wall_banks import BankPlan, round_cuts, total
from uniform_walls import classify, UNIFORM
from audit_pumping import partition


def literal_round(lists, m, n):
    """Split each original strip separately, checking each received part."""
    left = [[], []]
    used = [[0,0],[0,0]]
    cells = [0,0]
    count = [0,0]
    for i, parts in enumerate(lists):
        for x,y in parts:
            q,r = divmod(x,m)
            l,s = divmod(y,n)
            cells[i] += q*l
            if r and s:
                left[i].append((r,s))
            for d,width,unit,repeat in ((0,r,m,l),(1,s,n,q)):
                if not width:
                    continue
                for _ in range(repeat):
                    count[i] += 1
                    here = used[1-i][d] % unit
                    remainder = width
                    steps = 0
                    while remainder:
                        now = min(unit-here,remainder)
                        used[1-i][d] += now
                        remainder -= now
                        here = 0
                        steps += 1
                    assert 1 <= steps <= 2
    for i in (0,1):
        right, top = used[i]
        cells[i] -= (right+m-1)//m + (top+n-1)//n
        if right % m:
            left[i].append((m-right%m,n))
        if top % n:
            left[i].append((m,n-top%n))
    return tuple(map(tuple,left)),tuple(cells),sum(count)


class Check(TestCase):
    def test_literal(self):
        rng = Random(412871)
        runs = count = 0
        for _ in range(300):
            M,N = rng.randint(1,60),rng.randint(1,50)
            grids = [[(rng.randint(1,260),rng.randint(1,150)) for _ in range(rng.randint(1,6))]
                     for i in range(2)]
            got = round_cuts(grids,M,N,(10000,10000),-20000)
            tips, complete, visits = literal_round(grids,M,N)
            self.assertEqual(got.small,tips)
            self.assertEqual(got.remaining,tuple(20000+v for v in complete))
            self.assertEqual(got.cost,2*visits)
            runs += 1
            count += visits
        print("literal rounds",runs,"strip insertions",count,flush=True)

    def test_review_regressions(self):
        for a,b,mult,sw,sh,plus,remnant in (
                (250001,250003,10**24,47139500003,5120331924,0,((15,1),(15,2))),
                (16389,16391,UNIFORM,1,1,1,((4,3),(4,1)))):
            p = a*b
            W = (2 if a==250001 else 1)*mult*p + sw
            H = mult*p + sh
            K = W*H % p + plus*p
            self.assertTrue(classify(W,H,a,b,(W*H-K)//p))
            t = BankPlan(W,H,a,b,K)
            self.assertEqual(t.D,1)
            tips, complete, visits = literal_round(t.inputs.lists,t.M,t.N)
            self.assertEqual(tips,t.first.small)
            self.assertEqual(tuple(row[-1] for row in tips),remnant)
            self.assertEqual(t.second.small,((),()))
            # At D=1 every body consists exclusively of unit squares.
            for i, blocks in enumerate(tips):
                self.assertEqual(t.second.remaining[i]-12*t.M*t.N,total(blocks))
            print("full width",a,b,"K",K,"B",t.B,"M,N,D",t.M,t.N,t.D,
                  "bodies",remnant,"consumed",[u*v for u,v in remnant],
                  "visits",visits,flush=True)

        # An M by 7 input at D=2 sends an M by 6 body and its original M by 1 tail.
        test = round_cuts((((8,7),),()),2,2,(32,32),-64)
        self.assertEqual(test.remaining,(64+12,64-2))
        self.assertEqual(test.small,((),()))
        self.assertEqual(test.cost,8)

    def test_bounds(self):
        gen = Random(883891)
        n = units = trimmed = second = largest = peak = 0
        for bits in (8,15,35,42,70,120,240,500,1400):
            for _ in range(31):
                a = max(9,gen.getrandbits(bits))
                b = gen.choice((a+1,2*a-1,4*a+1,a*a+1,gen.randint(a+1,a*16)))
                if gcd(a,b)!=1:
                    continue
                p = a*b
                W,H = 8*p+gen.randrange(p),3*p+gen.randrange(p)
                star = footprint(W,H,a,b)
                for K in (star,star+p):
                    if not K:
                        continue
                    t = BankPlan(W,H,a,b,K)
                    self.assertLessEqual(t.k,K)
                    self.assertLess(t.count_limit,10**12*t.B)
                    self.assertEqual(sum(total(r) for r in t.inputs.lists),
                                     2*(t.k-total(t.inputs.initial_matches)))
                    trimmed += int(bool(t.inputs.initial_matches))
                    units += int(t.first is None)
                    second += int(bool(t.request_limit))
                    largest = max(largest,K.bit_length())
                    peak = max(peak,t.count_limit)
                    n += 1
        print("board calculations",n,"pretrimmed",trimmed,"unit-row",units,"small pairs needed",second,
              "largest K bits",largest,"highest proved step limit",peak,flush=True)

    def test_local_replacements(self):
        calls = n = arrays = large = 0
        for a,b in [(10**11+3,10**11+5),(10**11+3,167283679711)]:
            p=a*b
            W,H=2*UNIFORM*p+71717334244112756,UNIFORM*p+1000049115295
            k=rounded(W,H,a,b)
            K=k+p if k<p else k
            self.assertTrue(classify(W,H,a,b,(W*H-K)//p))
            t=BankPlan(W,H,a,b,K)
            self.assertGreater(t.D,1)
            self.assertGreater(t.request_limit,0)
            need = tuple(t.small_pairs())
            self.assertLessEqual(len(need),t.slots)
            for i in (0,1):
                self.assertEqual(sum(pair[i].w*pair[i].h for pair in need),total(t.smalls[i]))
            for sub in t.replacements():
                for i,ledger in enumerate(sub.ledgers):
                    self.assertTrue(partition(ledger.original,[row[i] for row in sub.pairs]))
                calls += 1
                n += len(sub.pairs)
                arrays += sum(arr is not None for _,_,arr in sub.pairs)
                large += sum(arr is not None and max(arr.width,arr.height)>=p for _,_,arr in sub.pairs)
        print("lattice requests from two actual boards",calls,"pairs",n,"cyclic arrays",arrays,
              "longer than a period",large,flush=True)


if __name__ == "__main__":
    main(verbosity=2)
