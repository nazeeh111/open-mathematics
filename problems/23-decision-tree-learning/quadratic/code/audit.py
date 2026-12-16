"""Replay of the cyclic tests, balance, and a cover-based tree.

The small examples exercise the combinatorial identities. They intentionally
do not instantiate the enormous SAT parameters. The large cap and name
tests use the actual thresholds and codes.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import isqrt
from pathlib import Path
from random import Random
import json
import sys

from cyclic import encode, evaluate, field, full, prefixes, prune, require, scan, windows
from levels import incompatible, prior, toy


def signs(a, row, ratio=64):
    good = 0
    checks = []
    text = [(row >> j) & 1 for j in range(a)]
    for i in range(a):
        s = text[i:]+text[:i]
        for j in range(1, a+1):
            if s[:j].count(0)*ratio > j:
                break
        else:
            good |= 1 << i
        checks.append(sum(1 << (h % a) for h in range(i, i+j)))
    return good, tuple(checks)


def all_masks():
    a = 4
    checks = cases = positive = ties = 0
    for row in range(16):
        for ratio in (2, 3, 4, 64):
            require(windows(a, row, ratio) == signs(a, row, ratio), "prefix")
    for rows in product(range(16), repeat=a):
        reference = evaluate(a, rows, 0, a*a)
        positive += len(reference)
        ties += int(len(evaluate(a, rows, 0, a*a, strict=True)) >= 2)
        require(len(reference) <= 1, "two final sources")
        # At a<64 the full-window condition allows no zero at all.
        unique = [i for i, r in enumerate(rows) if r == 15]
        require(reference == (unique if len(unique) == 1 else []), "raw gate")
        srcs = [i for i in range(a) if full(a, i, rows[i],
                lambda j, k: rows[j] >> k & 1, 0, a*a)]
        require(reference == srcs, "callback gate")
        mixed = evaluate(a, rows, 1, 9, 3)
        active = {i: windows(a, r, 3)[0] for i, r in enumerate(rows)
                  if windows(a, r, 3)[0].bit_count() >= 2}
        survivors = prune(a, active, 1)
        require(set(mixed) <= set(survivors), "unsafe elimination")
        for i in active:
            require(full(a, i, rows[i], lambda j, k: rows[j] >> k & 1, 1, 9, 3)
                    == (i in mixed), "capped test")
            checks += 1
        cases += 1
    require(positive == a*15**3 and ties > 0, "prefix mutation")
    return dict(masks=cases, exact_positive=positive, strict_collisions=ties,
                reduced_threshold_checks=checks)


def filtering():
    a = 8
    # Arbitrary eligible sets, including strict supersets of a half.
    # This tests the lemma without assuming they are achievable words.
    hs = [m for m in range(1 << a) if m.bit_count() >= a//2]
    pairs = shrinks = 0
    for i in range(a):
        for h in hs:
            small = prefixes(a, i, h)
            if h.bit_count() != a//2:
                for s in hs:
                    if s.bit_count() == a//2 and s & h == s:
                        large = prefixes(a, i, s)
                        for j in large:
                            require(not small[j] & ~large[j], "not nested")
                            shrinks += 1
            for j in range(i):
                for k in hs:
                    require(k & small[j] or h & prefixes(a, j, k)[i], "missing conflict")
                    pairs += 1
    # Exhaustive search over triples gives this tight directed cycle
    # at t=1. An unobserved rival can invalidate a retained source.
    cycle = [191, 251, 191] + [0]*5
    eligible = {i: windows(a, cycle[i], 4)[0] for i in range(3)}
    require(prune(a, eligible, 1) == [0, 1, 2], "not a tight cycle")
    require(evaluate(a, cycle, 1, 56, 4) == [0, 1, 2], "cycle replay")
    absent = [255]*3 + [0]*5
    require(prune(a, {0: 255}, 1) == [0] and not evaluate(a, absent, 1, 56, 4),
            "unseen rivals")
    rng = Random(93267)
    biggest, equal, kept_failures = 0, 0, 0
    for _ in range(3500):
        rows = [rng.randrange(1 << a) for i in range(a)]
        live = {i: windows(a, r, 4)[0] for i, r in enumerate(rows)
                if windows(a, r, 4)[0].bit_count() >= a//2 and rng.randrange(4)}
        kept = prune(a, live, 1)
        passes = set(evaluate(a, rows, 1, 17, 4))
        require(passes.intersection(live) <= set(kept), "unsafe prune")
        kept_failures += len(set(kept)-passes)
        biggest = max(biggest, len(kept))
        equal += int(len(kept) == 3)
    require(biggest <= 3, "pruning bound")
    return dict(pairs=pairs, strict_inclusions=shrinks, lists=3500,
                tight_cycle=cycle[:3], random_max=biggest, random_tight=equal,
                random_retained_failures=kept_failures)


def cap_and_coding():
    # A source with every position high asks only the top ranked start
    # of each rival. Rotate each rival to put that position first.
    a = q = 1024
    cap = 1000*q
    values = []
    for delta in [-1, 0, 1]:
        lengths = [1000]*(23-delta)+[1001]*(1000+delta)
        require(len(lengths) == a-1 and sum(lengths) == cap+delta, "cap setup")
        # A final run of zeroes first violates exactly at h.
        first = [h-(h//64+1) for h in lengths]
        calls = 0

        def ask(j, k):
            nonlocal calls
            calls += 1
            return int(k < first[j])

        rival, reads = scan(a, {j: 1 for j in range(a-1)}, ask, cap)
        require(reads == calls == min(cap, cap+delta), "read accounting")
        require((rival == 0) if delta <= 0 else (rival is None), "cap boundary")
        values.append([sum(lengths), reads, rival])
    # The actual majority of high starts is robust to arbitrary damage.
    # Up to three changes below q/1024 at q=4096. Count starts by
    # testing only prefixes ending at a zero, including wraparound.
    rng = Random(186430)
    a = 4096
    minimum = a
    for _ in range(64):
        zeros = rng.sample(range(a), 3)
        high = sum(all(64*r <= dist for r, dist in enumerate(sorted(
                    (i-start) % a + 1 for i in zeros), 1)) for start in range(a))
        require(high > a//2, "robust starts")
        minimum = min(high, minimum)
    codes = [encode(256, i) for i in range(64)]
    dist = min((l ^ r).bit_count() for l, r in combinations(codes, 2))
    require(dist == 8, "code distance")
    corruptions = 0
    for i, y in enumerate(codes):
        for flips in range(3):
            for mask in combinations(range(32), flips):
                word = y ^ sum(1 << j for j in mask)
                cand = [j for j, c in enumerate(codes) if (word ^ c).bit_count() <= 2]
                require(cand == [i], "decoder")
                corruptions += 1
    return dict(cap=values, code_distance=dist, corruptions=corruptions,
                sparse_cases=64, minimum_starts=minimum)


def nonlinear():
    # Graph partitions on 3 and 4 bits with *all* truth tables for two
    # or three free bits and one determined bit.
    # A nonlinear bit can follow the very free bits being forced.
    graphs = actual = nonaffine = 0
    for n in (2, 3):
        for f in range(1 << (1 << n)):
            def parity_input(x):
                return (f >> x) & 1
            affine = all(parity_input(i ^ j) ^ parity_input(0)
                         == parity_input(i) ^ parity_input(j)
                         for i in range(1 << n) for j in range(1 << n))
            for bit in (0, 1):
                graph = [(x, bit ^ parity_input(x)) for x in range(1 << n)]
                graphs += 1
                nonaffine += int(not affine)
                forced = {z for z in graph if z[0] == (1 << n)-1}
                bad = {z for z in graph if z[0] == (1 << n)-1 and z[1]}
                losses = forced - bad
                require(len(graph) <= (len(losses)+len(bad))*(1 << n), "local count")
                actual += len(forced)
            # Check coverage across both graphs.
            require(actual == graphs, "graph coverage")
    # A single distinguished graph can lose every forced point to
    # a rare bad event: the last bit is AND of six free bits in it.
    raw = [(x, x == 63) for x in range(64)]
    require(sum(x == 63 and not z for x, z in raw) == 0, "dependence")
    return dict(graphs=graphs, nonlinear=nonaffine, forced=actual,
                lost_all_on_one_graph=True)


def switch():
    g = toy(3, 1, 2, 2, 2, 1, 2, 2, 64, True)
    terms = list(g.dnf())
    incompatible(terms)
    require(prior(terms) == Q(1, 2), "balance")
    require(max(m.bit_count() for m, v in terms) <= g.width+1, "width")
    rng = Random(63902)
    points = [v | (rng.getrandbits(g.dim) & ~m) for m, v in terms]
    points += [rng.getrandbits(g.dim) for _ in range(1024)]
    for y in [0, g.cut-1, g.cut, g.cut+1, (1 << (g.width-g.length))-1]:
        for z, guard in product(range(2), repeat=2):
            points.append((y << (g.z+1)) | (z << g.z) | (guard*g.guard_mask))
    for x in points:
        f = g.switched(x)
        require(f == sum(x & m == v for m, v in terms), "DNF replay")
        require(f == g.realize(g.listed, lambda j: x >> j & 1, []), "tree replay")
        require(f >= g.switched(x & ~(1 << g.z)), "lost raw success")
    return dict(inputs=len(points), width=g.width+1, terms=len(terms), bits=g.dim,
                probability=str(g.mass), threshold=g.cut)


def levels():
    # Parameter-scaled example. First level allows one rival and has
    # three batches. The last level tolerates no rival. Both use the
    # same p=q=4 for this small test and twelve rival-bit positions.
    g = toy(9, 2, 4, 4, 4, 1, 12, 12)
    rng = Random(95438)
    limit = g.depth(9)
    hist = Counter()
    largest = queried = raw = 0

    def check(x):
        nonlocal largest, queried, raw
        seen = 0
        trace = []

        def ask(i):
            nonlocal seen
            require(0 <= i < g.dim, "input index")
            seen += 1
            return (x >> i) & 1

        y = g.realize(g.listed, ask, trace)
        require(y == g.switched(x) and seen <= limit, "oracle or depth")
        hist[tuple(trace)] += 1
        largest = max(largest, seen)
        queried += 1
        raw += int(y and not (x >> g.z) & 1)
        return y

    # Every possible owner, including a row owning multiple elements.
    forces = 0
    for i in range(len(g.owner)):
        for _ in range(16):
            pivots = sum(1 << j for j in rng.sample(range(g.z, g.dim), 5))
            m, v = g.force(i, pivots)
            require(v & ~m == 0 and check(v) == 1, "joint forcing")
            # z and threshold bits can follow arbitrary functions of
            # the forced coordinates without destroying these successes.
            y = v | (pivots & rng.getrandbits(g.dim))
            require(check(y) == 1, "nonlinear exterior")
            forces += 1
    # Adversarially leave all five primary singleton candidates, two
    # per full early batch. Only one will pass on the final level.
    crowded = 0
    for row in range(0, 9, 2):
        crowded |= row << (row*g.raw.b)
        crowded |= g.where[row].word(row, (row//2) % 2)
    crowded |= g.final.word(0, 0)
    require(check(crowded) == 1 and hist[5, 5, 1] == 1, "survivor trace")
    # Add ineligible-by-name rivals after screening. Their high starts
    # count even though they do not name any live claimant.
    crowded |= field(g.where[0].data(2), 4)
    require(check(crowded) == 0, "full early check omitted")
    # A repeated query and adaptive queries with both branches.
    x = 0
    for _ in range(2048):
        bit = check(x)
        x = rng.getrandbits(g.dim) ^ ((bit ^ 1) << g.z)
        if not rng.randrange(5):
            require(check(x) == check(x), "repeat")
    return dict(dim=g.dim, calls=queried, forces=forces, raw_ones=raw,
                max_queries=largest, bound=limit, crowded=[5, 5, 1])


def bounds():
    out = []
    require(17**16 < 2**(4*16+3), "binary weight")
    require(6**5 < 2**13, "moment")
    for r in (256, 512, 2048, 8192, 32768):
        H = 1 << r
        N = 1 << (32*r)
        k = ((1 << 16)*N//H) * (16*((H+r-1)//r))
        for u in sorted({1, r//256, max(1, isqrt(isqrt(r)))}):
            K, R = u*k//2048, k*H
            B = 1 << (95*r//8)
            P = (R-1)//B+1
            p = 1 << (43*r//4)
            q = 1 << (((2048*u*k-1).bit_length()+1)//2)
            J = (2048*u*k-1)//(p*p)+1
            t = 8*q//p
            # Finite arithmetic controls with illustrative polynomial
            # envelopes, not an instantiation of the whole SAT sampler.
            b = w = 16*H**4
            W = w*(b+B)
            U = W+2005*q
            V = W+9*(q+p)//8+(q*p).bit_length()-1
            depth = 1+max(U, q//2+k+P*(b+2*p)+1002*q*J*(2*t+1)+1002*q+b+W)
            require(2048*u*k <= q*q < 8192*u*k, "q")
            require(q*q//1024 >= 2*u*k and K//2 < q*q//1024, "slot capacity")
            require(V*16 <= 19*q and U <= 2006*q, "width and mass")
            require(depth <= 2*k+1, "depth")
            out.append(dict(r=r, u=u, log_q=q.bit_length()-1, safe=u <= r//256,
                            margin=(2*k+1-depth).bit_length()-1))
    return out


if __name__ == "__main__":
    record = dict(masks=all_masks(), filtering=filtering(), cap=cap_and_coding(),
                  graphs=nonlinear(), switched=switch(), levels=levels(), scales=bounds())
    data = json.dumps(record, sort_keys=True, indent=2)+"\n"
    name = Path(__file__).with_name("audit.json")
    if sys.argv[1:] == ["--write"]:
        name.write_text(data)
    require(data == name.read_text(), "stale certificate")
    print({k: r if k != "scales" else len(r) for k, r in record.items()})
