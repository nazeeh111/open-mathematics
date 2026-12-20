#!/usr/bin/env python3
"""Direct expansion of split-pool choices. No import from matching/.

Individually visit the Cartesian products, deplete the indicated budgets
and sum the retained mass for each occurrence of each request.
"""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from hashlib import sha256
from itertools import product
import json
from math import gcd, lcm, prod
from pathlib import Path
import sys
from tempfile import NamedTemporaryFile
import zlib

if not __debug__:
    raise RuntimeError("assertions required")
sys.path.insert(0, str(Path(__file__).resolve().parent))
def initialize(stem):
    global p, D, G, PD
    if stem in ("augmented","recombined"):
        import runpy
        from types import SimpleNamespace
        path = Path(__file__).resolve()
        data = json.loads((path.parents[1]/"matching"/(stem+"-plan.json")).read_bytes())
        graph = data["refinement"]
        size, stamp = {
            "augmented": (202, "7dcfeeb22a6aca30df6511f0a9ef085e843b4ebbe4138f6c346b5ae6a6575bcb"),
            "recombined": (223, "9621236f10ff9f28bacb88ab17016b7dec5fd5b3f4dc64e48b9c64fb86b4c9ec"),
        }[stem]
        assert len(graph["nodes"]) == size
        raw = json.dumps(graph,sort_keys=True,separators=(",",":")).encode()
        assert sha256(raw).hexdigest() == stamp
        namespace = runpy.run_path(str(path.with_name("paired.py")),
                                  init_globals={"PRODUCT_INPUT":graph})
        p = SimpleNamespace(**namespace)
    else:
        import paired
        p = paired
    D, G, PD = p.D, p.G, p.PD


# Independent checks on the outputs of each reconstruction.
CASES = {
    "recombined": dict(prior="augmented", units=3258852129543642, digits=15, phases=2,
                      parents=[1,2,4,4,4,4,10,11,12,12,13,14,14,15,15,15,15,1,1,5,6,8,9,10,11,11],
                      supplies=51, requests=63, left=[552,506,370,506,370],
                      right=[430,343,263,343,259], rows=701, cuts=92, count=35989286,
                      least=(144857569520821728459162, (71,28))),
    "augmented": dict(prior="phased", units=3258852129259142, digits=15, phases=2,
                      parents=[1,2,4,4,4,4,10,11,12,12,13,14,14,15,15,15,15,1,1,5,6,8,9,10,11,11],
                      supplies=51, requests=63, left=[552,506,370,506,370],
                      right=[430,343,263,343,259], rows=701, cuts=92, count=35989286,
                      least=(138276285823339219984317, (81,28))),
    "phased": dict(prior="shared", units=3258852128230299, digits=15, phases=2,
                   parents=[1,2,4,4,4,4,10,11,12,12,13,14,14,15,15,15,15,1,1,5,6,8,9,10,11,11],
                   supplies=51, requests=63, left=[552,506,370,506,370],
                   right=[430,343,263,343,259], rows=701, cuts=89, count=35989286,
                   least=(127516139489679794430976, (81,31))),
    "shared": dict(prior="refined", units=325885212822841, digits=14,
                   parents=[1,2,4,4,4,4,10,11,12,12,13,14,14,15,15,15,15,1,1,5,6,8,9,10,11,11],
                   supplies=51, requests=63, left=[552,506,370,506,370],
                   right=[430,343,263,343,259], rows=725, cuts=88, count=49466966,
                   least=(151629984638918244268598, (33,))),
    "partition": dict(prior="offers", units=3258852126518,
                      parents=[1,2,4,4,4,4,6,8,10,11,12,12,12,13,14,14,15,15,15,15],
                      supplies=44, requests=63, left=[484,444,344,444,343],
                      right=[430,343,267,343,261], rows=664, cuts=78, count=17380225,
                      least=(2228117976496129617029536, (53,53))),
    "consolidated": dict(prior="partition", units=3258852127116,
                         parents=[1,2,4,4,4,4,10,11,12,12,13,14,14,15,15,15,15],
                         supplies=40, requests=64, left=[514,476,370,476,370],
                         right=[430,343,269,343,262], rows=636, cuts=70, count=20420324,
                         least=(9567907724875777810848747, (19,19))),
    "refined": dict(prior="reroute", units=325885212821363, digits=14,
                    parents=[1,2,4,4,4,4,10,11,12,12,13,14,14,15,15,15,15,1,1,5,6,8,9,10,11,11],
                    supplies=51, requests=65, left=[552,506,370,506,370],
                    right=[431,344,265,344,260], rows=659, cuts=88, count=34767742,
                    least=(174756985246919078340683, (21,29))),
    "reroute": dict(prior="refit", units=325885212789638, digits=14,
                    parents=[1,2,4,4,4,4,10,11,12,12,13,14,14,15,15,15,15],
                    supplies=37, requests=64, left=[511,474,370,474,370],
                    right=[428,341,267,341,261], rows=525, cuts=72, count=25749614,
                    least=(117905883135000642461931, (49,39))),
    "refit": dict(prior="consolidated", units=325885212785586, digits=14,
                  parents=[1,2,4,4,4,4,10,11,12,12,13,14,14,15,15,15,15],
                  supplies=36, requests=64, left=[509,471,370,471,370],
                  right=[434,347,271,347,263], rows=564, cuts=70, count=28731780,
                  least=(126476269907607877197446, (29,))),
}


CASES["biased"] = dict(CASES["recombined"], prior="recombined", units=3258852129544913,
                       rows=790, cuts=90, count=32098880,
                       least=(104386731676754496824231, (3, 6)))


CASES["mixture"] = dict(CASES["biased"], prior="biased", units=3258852129545237,
                        phases=4, rows=800, count=39837111,
                        least=(116749991390117148889256, (3, 6)))


def physical_projection(plan, case):
    prior = p.load("matching/offers-plan")
    for key in ("closed", "atoms", "private", "order", "couplings", "quartets", "refinement"):
        if key == "refinement" and case["prior"] in ("phased","augmented","recombined","biased"):
            assert plan[key] == p.base[key]
        elif key == "couplings" and case["prior"] in ("refit","reroute","refined","shared","phased","augmented","recombined","biased"):
            expected = prior[key].copy()
            assert expected[43]["query"] == [2,1,49,7,9]
            expected[43] = dict(expected[43],query=[1,0,7,9,1,39])
            assert plan[key] == expected
        else:
            assert plan[key] == prior[key]
        if key not in ("private", "order", "couplings"):
            assert plan[key] == p.base[key]
    assert plan["private"][:-1] == p.base["private"]
    p.privates[49] = p.private_tree(plan["private"][-1])
    assert p.width(49) == 14
    assert plan["split"] == case["parents"]
    assert all(type(z) is int for z in plan["split"])
    aliases = {-i: k for i, k in enumerate(plan["split"], 19)}
    assert len(plan["policies"]) == case["supplies"]+case["requests"]
    mapped = []
    stats = Counter()
    for acts in plan["policies"]:
        assert 1 <= len(acts) <= 512 and len(acts) == len({tuple(r[1:]) for r in acts})
        rows = Counter()
        for n, j, *seq in acts:
            assert all(type(x) is int for x in (n, j, *seq)) and n > 0
            for a, k in enumerate(seq):
                if k in aliases:
                    assert j != a and (j == -1 or len(seq) >= 2)
                elif k < 0:
                    assert len(seq) == 1 and j == 0 and k >= -9
            rows[j, *[aliases.get(z,z) for z in seq]] += n
        stats[acts[0][1] == -1] += 1
        mapped.append([[n, *key] for key, n in rows.items()])
    assert stats == {True:case["supplies"], False:case["requests"]}
    physical = dict(plan, policies=mapped)
    tables, classes = p.row_tables(physical, added=True)
    assert list(map(len,tables[0])) == case["left"]
    assert list(map(len,tables[1])) == case["right"]
    return tables, classes, aliases


def parts(plan, classes, aliases, rnd):
    offers = defaultdict(list)
    asks = defaultdict(list)
    rates = plan["x"]

    def seq(g, m, tags, words):
        i = tags[0]
        physical = tuple(aliases.get(k,k) for k in words)
        for role, poly in p.joint(physical).items():
            c = role[i]
            if len(tags) == 2:
                c = p.classify(*tags, role)
                assert role in classes[g][c]
            use = []
            offsets = Counter()
            for pos, (k, r) in enumerate(zip(words, role, strict=True)):
                if pos in tags:
                    continue
                if k > 18:
                    assert r == p.PRIVATE
                else:
                    assert r in (0,1) and (k in aliases or 1 <= k <= 18)
                    use.append(2*abs(k)-2+r)
                    offsets[abs(k)] += 1
            assert max(offsets.values(), default=0) <= 3
            weight = Fraction(m*rnd(poly), PD)
            for u in use:
                weight *= Fraction(rates[u], D)
            assert int(weight) > 0
            asks[g,c].append((int(weight), tuple(use)))

    for g, actions in enumerate(plan["policies"]):
        for n, j, *w in actions:
            if j == -1:
                k, = w
                price = Fraction(n*G, PD)
                assert price.denominator == 1
                for r in (0,1):
                    offers[g,r].append((int(price), 2*(abs(k)-1)+r))
            else:
                seq(g, n, [j], w)
    for g, group in enumerate(plan["couplings"], len(plan["policies"])):
        i, j, *w = group["query"]
        seq(g, PD, [i,j], w)
    return offers, asks


def enumerate_side(block, offers, asks, rnd):
    for (src, tgt), poly in block.items():
        assert len(src)+len(tgt) <= 2
        factor = rnd(poly)*G**(2-len(src)-len(tgt))
        for ss in product(*(offers[pair] for pair in src)):
            s = tuple(v for _,v in ss)
            w = factor*prod(b for b,_ in ss)
            for tt in product(*(asks[pair] for pair in tgt)):
                uses = sum((items for _,items in tt), ())
                yield s, w*prod(z for z,_ in tt), uses


def products(plan, case, tables, classes, aliases, rnd):
    """Independently reconstruct the product for each common draw.
    Include the draw probability once in the right factor. The support
    table is also the input to the geometric comparisons.
    """
    def lottery():
        if not case.get("phases"):
            assert "phases" not in plan
            yield plan, Fraction(1)
            return
        rows = plan["phases"]
        assert isinstance(rows, list) and len(rows) == case["phases"]
        assert all(type(item[0]) is int and item[0] > 0 for item in rows)
        denominator = sum(item[0] for item in rows)
        split = [i for i, menu in enumerate(plan["policies"]) if len(menu) > 1]
        for n, probabilities in rows:
            menus = list(plan["policies"])
            assert isinstance(probabilities, list) and len(probabilities) == len(split)
            for i, nums in zip(split, probabilities, strict=True):
                assert len(nums) == len(menus[i])
                assert all(type(z) is int and 0 <= z <= PD for z in nums)
                assert sum(nums) == PD
                menus[i] = [[z]+menus[i][j][1:] for j, z in enumerate(nums) if z != 0]
            yield dict(plan, policies=menus), Fraction(n, denominator)

    for local, share in lottery():
        offers, asks = parts(local, classes, aliases, rnd)

        def right(poly):
            amount = int(share * rnd(poly))
            assert amount > 0
            return amount

        for i,j in p.schemes:
            yield (list(enumerate_side(tables[0][i], offers, asks, rnd)),
                   list(enumerate_side(tables[1][j], offers, asks, right)))


def direct(plan, cuts, case, checkpoint=None):
    tables, classes, aliases = physical_projection(plan, case)
    types = 2*(18+len(aliases))
    assert len(plan["x"]) == len(plan["u"]) == types
    assert all(type(n) is int and 0 < n < 2*D for n in plan["x"]+plan["u"])
    rnd = p.rounder(plan["numerator"])
    sides = list(products(plan, case, tables, classes, aliases, rnd))
    sigs = sorted({s for left, right in sides for s,_,_ in left if right})
    factors = [prod(plan["u"][s] for s in sig)*D**(2-len(sig)) for sig in sigs]
    common = gcd(*factors)
    coef = dict(zip(sigs, (v//common for v in factors), strict=True))
    assert len(sigs) == case["rows"] and sigs[0] == ()
    budget = defaultdict(dict)
    for s, use, n in cuts:
        assert type(n) is int and n > 0
        assert tuple(s) in coef and use == sorted(use) and tuple(use) not in budget[tuple(s)]
        budget[tuple(s)][tuple(use)] = n
    # Only the first two 35-pool plans have one signed unit vector per type.
    # In particular 88 decreases at 88 types need not be a diagonal system.
    signed = Counter()
    single = []
    for s, use, n in cuts:
        d = Counter(s)
        d.subtract(use)
        vector = {i:z for i,z in d.items() if z}
        assert vector and all(0 <= i < types for i in vector)
        for i,z in vector.items():
            signed[i] += z*n
        if len(vector)==1 and abs(next(iter(vector.values())))==1:
            single.append(next(iter(vector)))
    if case["prior"] in ("partition","consolidated","refined"):
        assert sorted(single) == list(range(types))
    if case["prior"] == "reroute":
        assert budget[(3,6)][()] == signed[3] > 0 > signed[6]
        assert len(single) == 87 and sum(t>0 for t in signed.values()) == 21
    initial = [0]*types
    kept = Counter()
    demand = {s:[0]*types for s in sigs}
    total = reduced = deleted = partial = repeated = 0
    resume_at = 0
    if checkpoint:
        # The usual replay takes no checkpoint. A local working file binds
        # the processed prefix to the exact alternative lists and proof data.
        script = sha256(Path(__file__).read_bytes()).hexdigest()
        prefix = sha256(json.dumps([script,plan,cuts,sides],separators=(",",":")).encode()).digest()
        if checkpoint.is_file():
            data = checkpoint.read_bytes()
            if data[:32] != sha256(prefix+data[32:]).digest():
                raise ValueError("changed expansion or damaged local checkpoint")
            state = json.loads(zlib.decompress(data[32:]))
            resume_at, total, reduced, deleted, partial, repeated, initial, pending, amounts = state
            assert 0 < resume_at <= len(sides)
            assert total == sum(len(c)*len(d) for c,d in sides[:resume_at])
            assert len(amounts) == len(sigs)
            for s, (mass, row) in zip(sigs, amounts, strict=True):
                assert len(row) == types and mass >= 0 and min(row) >= 0
                kept[s], demand[s] = mass, row
            budget.clear()
            for s, a, n in pending:
                budget[tuple(s)][tuple(a)] = n
            print("resume after", resume_at, "products", total, "choices", flush=True)
            del state, amounts, data
    for ix, (left, right) in enumerate(sides):
        if ix < resume_at:
            continue
        assert all(not s for s,_,_ in right)
        print("outer", p.schemes[ix % len(p.schemes)], "product", len(left), len(right), flush=True)
        total += len(left)*len(right)
        for s, v, a in left:
            row = demand[s]
            debit = budget[s]
            weight = v*coef[s]
            for _, u, b in right:
                w = weight*u
                assert w > 0
                charges = a+b
                if len(set(charges)) != len(charges):
                    repeated += 1
                if debit:
                    k = tuple(sorted(charges))
                    if k in debit:
                        cut = min(w, debit[k])
                        w -= cut
                        reduced += cut
                        debit[k] -= cut
                        if not debit[k]:
                            del debit[k]
                        if w:
                            partial += 1
                        else:
                            deleted += 1
                        for j in s:
                            initial[j] += cut
                        for j in charges:
                            initial[j] -= cut
                kept[s] += w
                for j in charges:
                    row[j] += w
        if checkpoint and ix+1 < len(sides):
            pending = [(s,a,n) for s,h in budget.items() for a,n in h.items()]
            state = [ix+1,total,reduced,deleted,partial,repeated,initial,pending,
                     [(kept[s],demand[s]) for s in sigs]]
            data = zlib.compress(json.dumps(state,separators=(",",":")).encode(),1)
            with NamedTemporaryFile(dir=checkpoint.parent,delete=False) as out:
                out.write(sha256(prefix+data).digest()+data)
            Path(out.name).replace(checkpoint)
            print("saved", ix+1, "products", total, "choices", flush=True)
    assert not any(budget.values()) and reduced == sum(n for s,t,n in cuts)
    assert all(v > 0 for v in kept.values())
    assert len(cuts) == case["cuts"] and total == case["count"]
    assert initial == [signed[i] for i in range(types)] and all(initial)
    print("choices", total, "repeated demand", repeated, "deleted", deleted,
          "partial", partial, "original imbalances", sum(bool(z) for z in initial), flush=True)
    return [(s, coef[s], kept[s], demand[s]) for s in sigs], total, reduced


def verify(plan, rows, total, reduced, stem):
    case = CASES[stem]
    types = len(plan["x"])
    receipt = p.load("matching/"+stem+"-totals")
    z = sum(v for s,c,v,d in rows)
    y = lcm(*(c for s,c,v,d in rows))
    B = [sum(v*s.count(i) for s,c,v,d in rows) for i in range(types)]
    requested = [sum(d[i] for s,c,v,d in rows) for i in range(types)]
    assert B == requested and all(n > 0 for n in B)
    assert z*y < 2**30000
    assert 0 < reduced*10**15 < (22 if stem == "augmented" else 17 if stem == "phased" else 2)*z
    assert all(y%c == 0 for s,c,v,d in rows)

    def gain(s,c):
        g = Fraction(z, c*G**6)
        for u in s:
            g *= Fraction(B[u]*D, (B[u]+B[u^1])*plan["x"][u])
        assert g > 1+Fraction(1,10**12)
        return int((g-1)*10**35)
    minimum, at = min((gain(s,c),s) for s,c,v,d in rows)
    assert (minimum,at) == case["least"]
    assert receipt == dict(threshold=plan["numerator"], choices=total, signatures=len(rows),
                           reductions=case["cuts"], removed=reduced, remaining=z, multiple=hex(y),
                           scaled_bits=(z*y).bit_length(), supply=B, minimum=minimum, at=list(at))
    print("balances", len(B), "minimum", minimum, "at", p.show_sig(at),
          "bits", z.bit_length(), y.bit_length(), (y*z).bit_length(), flush=True)
    return y*z


def parameters(t, z, choices, case):
    assert t == case["units"]*10**(30-case.get("digits",12))
    old = p.load("matching/"+case["prior"]+"-plan")["numerator"]
    assert t > old >= 3*D and 100*3**99*(t-old) > D and t**100 > old**100+D**100
    base = list(p.load("marks/comparisons").values())
    base.extend([p.load("data/liu"), *p.load("data/earlier-powers").values()])
    pairs = [(int(v["M"]), v["dimension"]) for v in base]+[(367,5),(134753,10)]
    assert len(pairs) == 23 and all(t**d > m*D**d for m,d in pairs)
    L = R = 10**40
    H = 10**24
    N = 10**500*z
    a = 2100
    assert 6*192*3 < 4096 and 300+(6*3+2*3)*75 == a
    K = 8192*63
    assert N%(L*z) == 0 and 1+Fraction(1,L)+Fraction(K,R) < 2
    assert 2+Fraction(K,L*R) < 3 and a*(3+2*H) < 10**28
    assert case["rows"] <= 1+126+126**2 < 16384 and choices+16385 < 10**30
    # log 2 < 7/10, log 10 < 5/2 by truncating exponential series.
    from math import factorial
    assert sum(Fraction(7,10)**j/factorial(j) for j in range(8)) > 2
    assert sum(Fraction(5,2)**j/factorial(j) for j in range(8)) > 10
    assert 1+2*R < 10**41
    loss = Fraction(5,L)+a*(Fraction(2,L)+Fraction(K,R))*Fraction(7,5)+Fraction(K,R)*(1+41*3)
    assert loss < Fraction(1,10**30)
    assert 2*10**30*L*(2*N.bit_length()+200*H) < N
    lower = (H-1)*(Fraction(1,10**12+1)-loss)-10-4*a*Fraction(7,5)-1
    assert lower > 10**10 and 10**40*10**10 > 10**28*Fraction(7,5)
    print("finite loss <", loss+Fraction(1,10**38), "log(W*)/S >", int(lower),
          "prior rate and", len(pairs), "finite tests", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checkpoint", type=Path, help="optional local file for resuming the expansion")
    parser.add_argument("--rows", type=Path, help="write the retained table to a new file")
    choice = parser.add_mutually_exclusive_group()
    choice.add_argument("--consolidated", action="store_true", help="use the first 35-pool plan")
    choice.add_argument("--refit", action="store_true", help="use the revised 35-pool plan")
    choice.add_argument("--reroute", action="store_true", help="change the partners in group 43")
    choice.add_argument("--shared", action="store_true", help="check the shared-policy update")
    choice.add_argument("--refined", action="store_true", help="check the 44-pool certificate")
    choice.add_argument("--phased", action="store_true", help="use the common draw for each copy")
    choice.add_argument("--augmented", action="store_true", help="change the nonprivate product codes")
    choice.add_argument("--recombined", action="store_true", help="use the recombined product codes")
    choice.add_argument("--biased", action="store_true", help="check the expanded menus and unequal phases")
    choice.add_argument("--mixture", action="store_true", help="check four conditional menus at each address")
    args = parser.parse_args()
    stem = "shared" if args.shared else "refined" if args.refined else "reroute" if args.reroute else "refit" if args.refit else "consolidated" if args.consolidated else "partition"
    if args.phased:
        stem = "phased"
    if args.augmented:
        stem = "augmented"
    if args.recombined:
        stem = "recombined"
    if args.biased:
        stem = "biased"
    if args.mixture:
        stem = "mixture"
    initialize("recombined" if stem in ("mixture", "biased") else stem)
    plan = p.load("matching/"+stem+"-plan")
    cuts = p.load("matching/"+stem+"-cuts")
    if args.biased:
        previous = p.load("matching/recombined-plan")
        assert plan.keys() == previous.keys()
        assert {k for k in plan if plan[k]!=previous[k]} == {"policies","x","u","numerator","phases"}
        assert [n for n,_ in plan["phases"]] == [510355184922410,489644815077590]
    if args.mixture:
        previous = p.load("matching/biased-plan")
        assert plan.keys() == previous.keys()
        assert {k for k in plan if plan[k]!=previous[k]} == {"x","u","numerator","phases"}
        assert [n for n,_ in plan["phases"]] == [331730466397045,178625356372334,
                                               200669880905659,288974296324962]
    rows, total, reduced = direct(plan, cuts, CASES[stem], args.checkpoint)
    z = verify(plan, rows, total, reduced, stem)
    parameters(plan["numerator"], z, total, CASES[stem])
    data = (json.dumps(rows, separators=(",",":"))+"\n").encode()
    if args.rows:
        with args.rows.open("xb") as out:
            out.write(data)
    print("PASS direct expansion, retained table SHA-256", sha256(data).hexdigest(), flush=True)


if __name__ == "__main__":
    main()
