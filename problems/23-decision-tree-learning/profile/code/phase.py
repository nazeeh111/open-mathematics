"""Exact certificates for the private routers in disjoint-xor.tex.

One calculation projects the entire nine-bit truth table. A second uses
the five extremal laws of an individual copy. The fourteen-leaf comparison
uses every pair of projections of two six-bit copies. Standard library only.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
import json
from pathlib import Path
import sys


def require(test, why):
    if not test:
        raise ArithmeticError(why)


def small(x):
    a, b, c, d = (bool(x & (1 << j)) for j in range(4))
    return 1 if ((not b) if a else (c and (b or d))) else -1


def full(x):
    # Direct implementation on nine bits, independent of the two-copy code.
    if x & 256:
        return (1 if x & 32 else -1) if x & 16 else (
            -1 if x & 64 and x & 160 else 1)
    return (-1 if x & 2 else 1) if x & 1 else (
        1 if x & 4 and x & 10 else -1)


def seven(x):
    return 1 if (x & 6 if x & 1 else x & 8 and x & 48) else -1


def law(values):
    return tuple(sorted((v, Q(m, len(values))) for v, m in Counter(values).items()))


def project(values, mask):
    totals = Counter()
    for x, sign in enumerate(values):
        totals[x & mask] += sign
    denom = len(values) >> mask.bit_count()
    return law([Q(total, denom) for total in totals.values()])


def router(left, right, root):
    out = Counter()
    if root:
        for v, p in left:
            out[v] += p/2
        for v, p in right:
            out[-v] += p/2
    else:
        for (v, p), (w, q) in product(left, right):
            out[(v-w)/2] += p*q
    return tuple(sorted(out.items()))


def extremal():
    # Sorted laws of 8 E[C | S]. Each row has 2^|S| equally likely entries.
    rows = ((-1,), (-4, 2), (-8, -4, 0, 8),
            (-8,)*4 + (0,) + (8,)*3, (-8,)*9 + (8,)*7)
    table = [small(x) for x in range(16)]
    require(sum(table) == -2, "bias")
    witnesses = [0]*5
    for mask in range(16):
        k = mask.bit_count()
        values = sorted(8*v for v, p in project(table, mask)
                        for _ in range(int(p*(1 << k))))
        upper = rows[k]
        require(len(values) == len(upper) and sum(values) == sum(upper), "mass")
        require(all(sum(values[:j]) >= sum(upper[:j])
                    for j in range(1, len(upper))), "convex order")
        witnesses[k] += tuple(values) == upper
    require(min(witnesses) > 0, "unattained majorant")
    return [law([Q(a, 8) for a in row]) for row in rows]


def bounds(dist, x, width):
    W = [(8*x*z, p) for z, p in dist]
    g = sum(abs(v)*p for v, p in W) - width - max(0, 7*x-8)
    tail = [sum(min(4, max(0, sign*v))*p for v, p in W) for sign in (1, -1)]
    return g, g-tail[0], g-tail[1]


def extrema(records, x):
    out = []
    for k in range(10):
        trials = [bounds(dist, x, k) for width, dist in records if width == k]
        out.append(tuple(max(a) for a in zip(*trials)))
    return out


def private_router():
    table = [full(x) for x in range(512)]
    require(not sum(table), "balance")
    for x in range(512):
        require(table[x] == (-small((x >> 4) & 15) if x & 256
                              else small(x & 15)), "truth table")
    copies = [small(x) for x in range(16)]
    projected = [project(copies, m) for m in range(16)]
    masks = []
    for m in range(512):
        p = project(table, m)
        q = router(projected[m & 15], projected[(m >> 4) & 15], m >> 8)
        require(p == q, "conditional distribution")
        masks.append((m.bit_count(), p))
    rows = extremal()
    reduced = [(i+j+r, router(rows[i], rows[j], r))
               for i, j, r in product(range(5), range(5), range(2))]
    report = {}
    for x in (Q(8, 7), Q(4, 3)):
        a, b = extrema(masks, x), extrema(reduced, x)
        require(a == b, "failure of five-law check")
        require(all(g <= 1 and u <= 0 and v <= 0 for g, u, v in a), "base bound")
        require(all(u == v for _, u, v in a), "opposite signs")
        report[str(x)] = {"gain": [str(y[0]) for y in a],
                          "gain_minus_tail": [str(y[1]) for y in a]}
    # Giving the repeated input two independent coordinates makes the
    # proposed bound false. Expose the two simple signs and the router.
    split = [(-1 if x & 2 else 1) if x & 1 else
             (1 if x & 4 and x & 24 else -1) for x in range(32)]
    bad = project(split, 2)
    broken = bounds(router(bad, bad, 1), Q(8, 7), 3)[0]
    require(broken == Q(11, 7), "reuse negative control")
    return {"subsets": len(masks), "reduced_cases": len(reduced),
            "upper": report, "split_gain": str(broken)}


def residual(dist, w):
    pairs = [(z*w, p, min(2, max(-2, z*w))) for z, p in dist]
    mean = sum(r*p for _, p, r in pairs)
    return sum((abs(v-r+mean) + (r-mean)**2/4)*p for v, p, r in pairs)


def comparison():
    # The earlier fourteen-leaf construction from review. The conditional
    # law factors through two disjoint copies; aggregate identical cases.
    table = [seven(x) for x in range(64)]
    require(sum(table) == 8, "seven-leaf bias")
    cases = Counter((m.bit_count(), project(table, m)) for m in range(64))
    report = {}
    for w, upper in ((Q(48, 5), Q()), (Q(32, 3), Q(2, 3))):
        peak = Q(-100)
        trials = 0
        for ((k, a), u), ((l, b), v) in product(cases.items(), repeat=2):
            for r in range(2):
                cost = residual(router(a, b, r), w)
                peak = max(peak, cost-k-l-r)
                trials += u*v
        require(trials == 8192 and peak == upper, "comparison upper bound")
        report[str(w)] = str(peak)
    return {"subsets": trials, "peaks": report}


def phase_bounds():
    count = 0
    for den in range(1, 96):
        for num in range(den, 2*den+1):
            x = Q(num, den)
            B = (x-1)*(2-x)/(2*x)
            A = (x-1)*min(1-x/4, 2-x)/(2*x)
            if x <= Q(4, 3):
                weight = 2*(x-1)
                hi = ((1-weight)*(x-1) + weight*max(0, 7*x-8)/8)/(2*x)
            else:
                hi = B
            require(A <= hi <= B, "sandwich")
            require((hi == B) == (x == 1 or x >= Q(4, 3)), "upper equality")
            require((hi == A) == (x == 1 or x >= Q(8, 7)), "closed interval")
            count += 1
    return count


def main():
    result = dict(private=private_router(), comparison=comparison(),
                  phases=phase_bounds())
    record = Path(__file__).with_suffix(".json")
    contents = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if sys.argv[1:] == ["--write"]:
        record.write_text(contents)
    require(record.read_text() == contents, "record mismatch")
    print(result)


if __name__ == "__main__":
    main()
