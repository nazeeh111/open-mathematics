#!/usr/bin/env python3
"""Verify a split-pool certificate or generate its small balance correction.

The only search here selects classes whose unnormalized weights can be
decreased. Replaying a supplied correction uses just integer arithmetic.
"""

from collections import Counter, defaultdict
from hashlib import sha256
from itertools import chain, product
from math import gcd, lcm, prod
from pathlib import Path
import argparse
import json

if not __debug__:
    raise RuntimeError("assertions required")
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
import bilateral as b
from flow import G, PROB, valuation

ROOT = Path(__file__).resolve().parent
D = 10**30


def normalize(plan):
    """Translate to physical labels without identifying different policies."""
    parents = plan["split"]
    assert isinstance(parents, list) and all(type(k) is int and 1 <= k <= 18 for k in parents)
    q = 18 + len(parents)
    assert 18 < q <= 63
    for name in ("u", "x"):
        assert len(plan[name]) == 2*q
        assert all(type(n) is int and 0 < n < 2*D for n in plan[name])

    def mapped(k):
        return parents[-k-19] if -q <= k <= -19 else k

    def translate(w, local):
        assert all(type(k) is int for k in w)
        assert all(1 <= w[j] <= 9 for j in local)
        return tuple(mapped(k) for k in w)

    # Coalesce duplicate instructions *only* in this shadow geometry.
    # Actual parent uses and probabilities are read from the original lists.
    shadow = dict(plan, x=plan["x"][:36], u=plan["u"][:36], policies=[], couplings=[])
    for policy in plan["policies"]:
        assert 1 <= len(policy) <= 512
        assert len(set(tuple(a[1:]) for a in policy)) == len(policy)
        collect = Counter()
        for n, j, *w in policy:
            assert type(j) is int and type(n) is int and 0 < n <= PROB
            if j == -1:
                assert len(w) == 1 and (1 <= w[0] <= 18 or -q <= w[0] <= -19)
                physical = translate(w, ())
            elif len(w) == 1:
                assert j == 0 and -9 <= w[0] <= 18
                physical = tuple(w)
            else:
                assert 0 <= j < len(w)
                physical = translate(w, (j,))
            collect[j, *physical] += n
        shadow["policies"].append([[n, *record] for record, n in collect.items()])
    for entry in plan["couplings"]:
        i, j, *w = entry["query"]
        assert i != j and 0 <= i < len(w) and 0 <= j < len(w)
        shadow["couplings"].append(dict(entry, query=[i, j, *translate(w, (i, j))]))
    return q, shadow, mapped


def geometry(plan, doc, prepared):
    q, shadow, _ = normalize(plan)
    edits = json.loads((ROOT/"slots.json").read_bytes())
    _, _, _, g, marks, sides = prepared
    specs, need = b.decode(shadow)
    paired = b.coupled_rows(shadow, need)
    assert tuple(map(tuple, doc["scheme"]["rows"])) == b.LINKS
    chosen = b.closed_tables(doc, shadow)
    need.update(w for j, w in chosen.values())
    from leafdag import refined
    frames = refined(shadow, b.joint_frames(doc, shadow))
    frames = b.private(doc["auxiliary"], frames, shadow["private"])
    assert shadow["quartets"] == 2
    terms = b.revised_books(doc, frames, sides, need)
    value = b.substitute(g, chosen, terms)
    a = b.blocks(doc, g, marks, edits, specs, shadow["left"], True, shadow["order"], value)
    c = b.blocks(doc, g, marks, edits, specs, shadow["tags"], False, value=value, paired=paired)
    print("pools", q, "lists", len(terms), "role vectors", sum(map(len, terms.values())),
          "ordinary policies", len(specs), flush=True)
    return a, c, terms


def instructions(plan, books):
    q, _, mapped = normalize(plan)
    x = plan["x"]
    val = valuation(plan["numerator"], 70)
    supplies = defaultdict(list)
    requests = defaultdict(list)

    def index(k, a):
        assert 1 <= k <= 18 or -q <= k <= -19
        return 2*(abs(k)-1)+a

    def charge(g, n, w, local):
        seq = tuple(w) if len(w) == 1 else tuple(mapped(z) for z in w)
        table = books[b.physical(seq, plan["private"])]
        for r, h in table.items():
            use = tuple(index(k, a) for i, (k, a) in enumerate(zip(w, r, strict=True))
                        if i not in local and k <= 18)
            cost = val(h)*n*prod(x[k] for k in use)//(PROB*D**len(use))
            assert cost > 0
            role = r[local[0]]
            if len(local) == 2 and role:
                role += r[local[1]]
            requests[g, role].append((cost, use))

    for g, actions in enumerate(plan["policies"]):
        for n, i, *w in actions:
            if i == -1:
                for a in (0, 1):
                    assert G*n % PROB == 0
                    supplies[g, a].append((G*n//PROB, index(w[0], a)))
            else:
                charge(g, n, w, (i,))
    for g, record in enumerate(plan["couplings"], len(plan["policies"])):
        i, j, *w = record["query"]
        charge(g, PROB, w, (i, j))
    return val, supplies, requests


def expand(plan, tables, ratio=(1, 1)):
    left, right, books = tables
    val, supplies, requests = instructions(plan, books)

    def part(table, share=(1, 1)):
        out = defaultdict(Counter)
        count = Counter()
        for (s, t), word in table.items():
            v = (val(word)*share[0]//share[1])*G**(2-len(s)-len(t))
            assert v > 0
            asks = Counter()
            cnt = 0
            for orders in product(*(requests[tag] for tag in t)):
                w = tuple(sorted(chain.from_iterable(z for c, z in orders)))
                asks[w] += prod(c for c, z in orders)
                cnt += 1
            for places in product(*(supplies[tag] for tag in s)):
                sig = tuple(k for c, k in places)
                z = v*prod(c for c, k in places)
                count[sig] += cnt
                for key, w in asks.items():
                    out[sig][key] += z*w
        return out, count

    def moments(a):
        used = Counter()
        for seq, w in a.items():
            for u in seq:
                used[u] += w
        return sum(a.values()), used

    V = Counter()
    demand = defaultdict(Counter)
    choices = 0
    lookup = []
    for i, j in b.LINKS:
        a, ca = part(left[i])
        d, cb = part(right[j], ratio)
        assert set(d) == {()}
        d = d[()]
        m, right_req = moments(d)
        lookup.append((a, d))
        for sig, w in a.items():
            if not ca[sig]:
                continue
            choices += ca[sig]*cb[()]
            h, f = moments(w)
            V[sig] += h*m
            for v, c in f.items():
                demand[sig][v] += c*m
            for v, c in right_req.items():
                demand[sig][v] += c*h
    assert 0 < len(V) < 16384 and () in V and choices+len(V)+1 < 10**30
    print("signatures", len(V), "alternatives before reductions", choices, flush=True)
    return V, demand, choices, lookup


def stages(plan):
    """Read a common phase once per copy. The ordinary policies specify
    the supports for the geometry test, including unused possibilities.
    Only the probabilities in each phase enter the mass calculation.
    """
    phases = plan["phases"]
    assert isinstance(phases, list) and 1 <= len(phases) <= 256
    assert all(type(n) is int and n > 0 for n, _ in phases)
    total = sum(n for n, _ in phases)
    for n, weights in phases:
        assert type(weights) is list
        row = iter(weights)
        menus = []
        for actions in plan["policies"]:
            if len(actions) == 1:
                menus.append(actions)
                continue
            nums = next(row)
            assert type(nums) is list and all(type(v) is int and v >= 0 for v in nums)
            assert sum(nums) == PROB
            menus.append([[v, *r[1:]] for v, r in zip(nums, actions, strict=True) if v])
        assert list(row) == []
        yield (n, total), dict(plan, policies=menus)


def combined(plan, tables):
    """Sum phase-tagged alternatives, retaining phases in the lookup
    of budgets so that only pairs from the same phase are counted.
    """
    if "phases" not in plan:
        return expand(plan, tables)
    value = Counter()
    used = defaultdict(Counter)
    choices = 0
    lookup = []
    for ratio, local in stages(plan):
        x, y, count, pairs = expand(local, tables, ratio)
        value.update(x)
        for sig, seq in y.items():
            used[sig].update(seq)
        choices += count
        lookup.extend(pairs)
    assert 0 < len(value) < 16384 and () in value and choices+len(value)+1 < 10**30
    print("joint signatures", len(value), "alternatives", choices, flush=True)
    return value, used, choices, lookup


def initial(plan, raw):
    V, demand, _, _ = raw
    c = {s: D**(2-len(s))*prod(plan["u"][i] for i in s) for s in V}
    common = gcd(*c.values())
    c = {s: w//common for s, w in c.items()}
    B, A = Counter(), Counter()
    for s, w in V.items():
        assert w > 0 and len(s) <= 2
        for k in s:
            B[k] += c[s]*w
        for k, v in demand[s].items():
            A[k] += c[s]*v
    assert set(B) == set(A) == set(range(len(plan["x"])))
    assert min(B.values()) > 0 and min(A.values()) > 0
    return sum(c[s]*w for s, w in V.items()), c, B, A


def candidates(raw, c):
    """Lower bounds on removable masses. All uses are in one factor."""
    V, _, _, lookup = raw
    used = Counter()
    for a, d in lookup:
        for s, choices in a.items():
            if s not in V:
                continue
            for w, z in choices.items():
                if len(w) <= 2:
                    used[s, w] += z*d[()]*c[s]
            if len(s) <= 1 and choices[()]:
                for w, z in d.items():
                    if w and len(w) <= 2:
                        used[s, w] += z*choices[()]*c[s]
    return used


def propose(raw, initial_data, scale=10**12):
    """Find short positive sums of available columns equal to signed unit vectors."""
    Z, c, B, A = initial_data
    viable = {}
    for (s, w), n in candidates(raw, c).items():
        if n*scale <= Z:
            continue
        delta = Counter(s)
        delta.subtract(w)
        v = tuple(sorted((i, z) for i, z in delta.items() if z))
        if v:
            viable[v] = max(viable.get(v, (0, ())), (n, (s, w)))
    unit = {v[0]: (v,) for v in viable if len(v) == 1 and abs(v[0][1]) == 1}
    while True:
        new = {}
        for v in sorted(viable):
            for i, b0 in v:
                if abs(b0) != 1 or (i, b0) in unit:
                    continue
                terms = [(j, -e//abs(e)) for j, e in v if j != i for _ in range(abs(e))]
                if all(tag in unit for tag in terms):
                    cols = (v,) + sum((unit[t] for t in terms), ())
                    if (i, b0) not in new or len(cols) < len(new[i, b0]):
                        new[i, b0] = cols
        if not new:
            break
        unit.update(new)
    trim = Counter()
    for k in B:
        err = B[k]-A[k]
        if err:
            for v in unit[k, 1 if err > 0 else -1]:
                trim[viable[v][1]] += abs(err)
    return [[list(s), list(w), n] for (s, w), n in sorted(trim.items())]


def verify(plan, raw, reductions, previous="offers"):
    """Check the mass budget, all exact balances and every signature gain."""
    V, demand, J, _ = raw
    Z, c, B, A = initial(plan, raw)
    start = Z
    used = candidates(raw, c)
    mass = Counter({s: c[s]*v for s, v in V.items()})
    seen = set()
    for sig, req, n in reductions:
        assert all(type(i) is int for i in sig+req)
        pair = s, w = tuple(sig), tuple(req)
        assert pair not in seen and type(n) is int and 0 < n <= used[pair]
        seen.add(pair)
        mass[s] -= n
        for i in s:
            B[i] -= n
        for i in w:
            A[i] -= n
        Z -= n
    assert B == A and min(B.values()) > 0 and min(mass.values()) > 0
    assert sum(mass.values()) == Z and 0 < Z <= start
    Y = lcm(*c.values())
    assert Z*Y <= 2**30000

    def gain(s):
        up = Z*prod(D*B[i] for i in s)
        down = c[s]*G**6*prod((B[i]+B[i^1])*plan["x"][i] for i in s)
        assert up*10**12 > down*(10**12+1)
        return (up-down)*10**35//down
    minimum, key = min((gain(s), s) for s in c)
    t = plan["numerator"]
    b.compare({"threshold": t}, previous+"-plan.json")
    save = dict(threshold=t, choices=J, signatures=len(c),
                reductions=len(seen), removed=start-Z, remaining=Z,
                multiple=hex(Y), scaled_bits=(Z*Y).bit_length(),
                supply=[B[k] for k in range(len(B))],
                minimum=minimum, at=list(key))
    print("decreases", len(seen), "balances", len(B), "Z bits", save["scaled_bits"],
          "minimum", minimum, "at", key, flush=True)
    return save


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--generate", action="store_true",
                        help="construct the reductions and totals in new files")
    parser.add_argument("--derive", action="store_true",
                        help="also check the deterministic choice of reductions")
    choice = parser.add_mutually_exclusive_group()
    choice.add_argument("--consolidated", action="store_true", help="use the first 35-pool plan")
    choice.add_argument("--refit", action="store_true", help="use the revised 35-pool plan")
    choice.add_argument("--reroute", action="store_true", help="change the partners in group 43")
    choice.add_argument("--refined", action="store_true", help="check the 44-pool certificate")
    choice.add_argument("--shared", action="store_true", help="check the shared-policy update")
    choice.add_argument("--phased", action="store_true", help="use the common draw for each copy")
    choice.add_argument("--augmented", action="store_true", help="use the revised products and common bit")
    choice.add_argument("--recombined", action="store_true", help="use the recombined product codes")
    choice.add_argument("--biased", action="store_true", help="use the fitted phase weight and expanded menus")
    choice.add_argument("--mixture", action="store_true", help="use four phases on the expanded menus")
    choice.add_argument("--trial", type=Path, help="test a search plan directly, without saving files")
    args = parser.parse_args()
    stem = "consolidated" if args.consolidated else "partition"
    previous = "partition" if args.consolidated else "offers"
    if args.refit:
        stem, previous = "refit", "consolidated"
    if args.reroute:
        stem, previous = "reroute", "refit"
    if args.refined:
        stem, previous = "refined", "reroute"
    if args.shared:
        stem, previous = "shared", "refined"
    if args.phased:
        stem, previous = "phased", "shared"
    if args.augmented:
        stem, previous = "augmented", "phased"
    if args.recombined:
        stem, previous = "recombined", "augmented"
    if args.biased:
        stem, previous = "biased", "recombined"
    if args.mixture:
        stem, previous = "mixture", "biased"
    if args.trial:
        assert not args.generate
        previous = "shared"
    path = args.trial or ROOT/(stem+"-plan.json")
    plan = json.loads(path.read_bytes())
    print("plan SHA-256", sha256(path.read_bytes()).hexdigest(), flush=True)
    if not args.trial:
        assert ("phases" in plan) == (args.phased or args.augmented or args.recombined or args.biased or args.mixture)
    doc = b.inputs()
    raw = combined(plan, geometry(plan, doc, b.prepare(doc, True)))
    corrections = ROOT/(stem+"-cuts.json")
    totals = ROOT/(stem+"-totals.json")
    # Small pools can be much rarer than the old candidate filter.
    # This filter affects discovery only. verify checks all actual budgets.
    scale = 10**14 if args.mixture or (args.trial and len(plan.get("phases", [])) > 2) else 10**12
    if args.generate or args.trial:
        cuts = propose(raw, initial(plan, raw), scale)
    else:
        cuts = json.loads(corrections.read_bytes())
        if args.derive:
            assert cuts == propose(raw, initial(plan, raw), scale)
    proof = verify(plan, raw, cuts, previous)
    if args.trial:
        print("PASS trial", proof["threshold"], "cuts", len(cuts), flush=True)
        return
    if args.generate:
        for file, data in [(corrections, cuts), (totals, proof)]:
            with file.open("x") as out:
                json.dump(data, out, indent=1)
                out.write("\n")
    else:
        assert proof == json.loads(totals.read_bytes())
    print("PASS split pools", proof["threshold"], flush=True)


if __name__ == "__main__":
    main()
