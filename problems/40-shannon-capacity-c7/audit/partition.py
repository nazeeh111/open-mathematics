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

if not __debug__:
    raise RuntimeError("assertions required")
sys.path.insert(0, str(Path(__file__).resolve().parent))
import paired as p
from paired import D, G, PD


# Independent checks on the outputs of each reconstruction.
CASES = {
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
}


def physical_projection(plan, case):
    prior = p.load("matching/offers-plan")
    for key in ("closed", "atoms", "private", "order", "couplings", "quartets", "refinement"):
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


def direct(plan, cuts, case):
    tables, classes, aliases = physical_projection(plan, case)
    types = 2*(18+len(aliases))
    assert len(plan["x"]) == len(plan["u"]) == types
    assert all(type(n) is int and 0 < n < 2*D for n in plan["x"]+plan["u"])
    rnd = p.rounder(plan["numerator"])
    offers, asks = parts(plan, classes, aliases, rnd)
    sides = [(list(enumerate_side(tables[0][i], offers, asks, rnd)),
              list(enumerate_side(tables[1][j], offers, asks, rnd))) for i,j in p.schemes]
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
    if case["cuts"] == types:
        coordinates = set()
        for s, use, n in cuts:
            d = Counter(s)
            d.subtract(use)
            k, = [i for i,z in d.items() if z]
            assert abs(d[k]) == 1
            coordinates.add(k)
        assert coordinates == set(range(types))
    initial = [0]*types
    kept = Counter()
    demand = {s:[0]*types for s in sigs}
    total = reduced = deleted = partial = repeated = 0
    for ix, (left, right) in enumerate(sides):
        assert all(not s for s,_,_ in right)
        print("outer", p.schemes[ix], "product", len(left), len(right), flush=True)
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
    assert not any(budget.values()) and reduced == sum(n for s,t,n in cuts)
    assert all(v > 0 for v in kept.values())
    assert len(cuts) == case["cuts"] and total == case["count"]
    assert any(initial)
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
    assert 0 < reduced*10**15 < 2*z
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
    assert t == case["units"]*10**18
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
    parser.add_argument("--rows", type=Path, help="write the retained table to a new file")
    parser.add_argument("--consolidated", action="store_true", help="use 35 pools")
    args = parser.parse_args()
    stem = "consolidated" if args.consolidated else "partition"
    plan = p.load("matching/"+stem+"-plan")
    cuts = p.load("matching/"+stem+"-cuts")
    rows, total, reduced = direct(plan, cuts, CASES[stem])
    z = verify(plan, rows, total, reduced, stem)
    parameters(plan["numerator"], z, total, CASES[stem])
    data = (json.dumps(rows, separators=(",",":"))+"\n").encode()
    if args.rows:
        with args.rows.open("xb") as out:
            out.write(data)
    print("PASS direct expansion, retained table SHA-256", sha256(data).hexdigest(), flush=True)


if __name__ == "__main__":
    main()
