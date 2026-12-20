"""List both signs of short prime certificates of a sparse binary polynomial.

Monomials are nonnegative integer masks, with 0 for the constant one.
Patterns are (pinned coordinates, their one-bits). Only standard Python
and exact rational arithmetic are used.
"""
from collections import defaultdict
from fractions import Fraction
from itertools import groupby, product
from operator import itemgetter
from pathlib import Path
from random import Random
import json
import sys

from charge import anf, bits, primes, require, table


def restrict(poly, pins, ones):
    ans = set()
    for term in poly:
        if not term & pins & ~ones:
            ans.symmetric_difference_update((term & ~pins,))
    return frozenset(ans)


def degree(poly):
    return max((v.bit_count() for v in poly), default=0)


def rate(r):
    return Fraction(8, max(16, 6*r+1))


def leading(poly, B):
    return min(poly, key=lambda m: (-(m & B).bit_count(), m))


def residual(poly, B, pins, ones):
    # Highest surviving z-degree and its exterior coefficients are
    # invariant under flips of the remaining z-bits.
    cols = defaultdict(list)
    for term in restrict(poly, pins, ones):
        cols[term & B].append(term & ~B)
    d = B.bit_count()
    k = degree(cols)
    if not k:
        return d, ()
    arg = min((u for u in cols if u.bit_count() == k), key=lambda u: (degree(cols[u]), u))
    return d-k, cols[arg]


def add_weight(out, base, extension, weight):
    s, x = base
    u, y = extension
    require(not s & u and not y & ~u and not x & ~s, "disjoint extensions")
    out[s | u, x | y] += weight


def forced_literal(g):
    """Find a singleton zero prime of a nonconstant polynomial."""
    support = 0
    for word in g:
        support |= word
    for bit in bits(support):
        for value in (0, bit):
            if not restrict(g, bit, value):
                return bit, value
    return None


def signed_cover(poly, target, d, c):
    """Cover the requested sign of a nonconstant exterior coefficient.

    The two refinements use c=3 and c=2, in that order. When peeling
    singletons, later choices avoid the peeled coordinates.
    """
    k = degree(poly)
    require(0 < k < d and c in (2, 3), "signed problem")
    H = d+c
    g = frozenset(poly)
    if target:
        g ^= frozenset({0})
    out = defaultdict(Fraction)
    while degree(g):
        choice = forced_literal(g)
        if choice is None:
            break
        i, v = choice
        out[choice] += 1
        g = restrict(g, i, i ^ v)
        require(g, "both bits force zero")
    u = degree(g)
    if u:
        R = min(2*u, u+c+1)
        pairs = defaultdict(Fraction)
        for pins, w in local(g, c+1).items():
            if pins[0].bit_count() >= 2:
                pairs[pins] += w
                continue
            sub = restrict(g, *pins)
            require(sub, "missed singleton")
            if degree(sub):
                for add, v in local(sub, c+1).items():
                    add_weight(pairs, pins, add, w*v)
        require(all(s.bit_count() >= 2 for s, _ in pairs), "second step")
        require(sum(a/R**s.bit_count() for (s, _), a in pairs.items()) <= 1,
                "double step cost")
        require(R*R*(d-1) <= u*H*H, "discount")
        for key, w in pairs.items():
            out[key] += w
    require(sum(a/H**s.bit_count() for (s, _), a in out.items()) <= Fraction(k, d-1),
            "signed cost")
    return out


def local(poly, c=2):
    """A cover at base d+c, also valid at all larger bases."""
    B = leading(poly, -1)
    I, d = list(bits(B)), B.bit_count()
    require(d > 0 and c in (2, 3, 4), "local budget")
    H = d+c
    if 2*d <= H:
        return {(i, b): Fraction(1) for i in I for b in (0, i)}
    off = sum(i for i in I if B ^ i in poly)
    rank = {}
    first = {}
    loss = {}
    second = {}
    for i in I:
        rank[i], first[i] = residual(poly, B, i, off & i)
    for i in I:
        for j in I:
            if i != j and rank[j] <= rank[i]+1:
                loss[i, j], second[i, j] = residual(poly, B, i | j, (off ^ j) & (i | j))
    b = {i: rate(rank[i]) for i in I}
    for _ in range(d-1):
        prev = b.copy()
        for (i, j), s in loss.items():
            b[j] = max(b[j], prev[i]-rate(s+1))
        if b == prev:
            break
    for i in I:
        if rank[i] == d:
            b[i] = rate(d)
    out = defaultdict(Fraction)

    def extend(pin, val, side, amt, target=0):
        if not degree(side):
            return
        if c == 4:
            for bit in bits(leading(side, -1)):
                add_weight(out, (pin, val), (bit, 0), amt)
                add_weight(out, (pin, val), (bit, bit), amt)
        else:
            for extension, w in signed_cover(side, target, d, c).items():
                add_weight(out, (pin, val), extension, amt*w)

    for i in I:
        z = off & i
        out[i, z] += 1 if rank[i] == d else 1-b[i]
        out[i, z ^ i] += b[i]
        if rank[i] < d:
            require(b[i]*degree(first[i]) <= Fraction(4, 3), "initial price")
            extend(i, z, first[i], b[i])
        if rank[i] == 1:
            extend(i, z ^ i, first[i], b[i], target=1)
    for (i, j), s in loss.items():
        if b[i] <= b[j]:
            continue
        k = (i | j, (off ^ j) & (i | j))
        amt = b[i]-b[j]
        require(amt <= rate(s+1), "propagation")
        if s == d:
            out[k] += amt
        else:
            extend(*k, second[i, j], amt)
    require(all(1 <= s.bit_count() <= 3*(5-c) and w >= 0
                for (s, _), w in out.items()), "arity or sign")
    require(sum(w / H**s.bit_count() for (s, _), w in out.items()) <= 1, "local cost")
    return out


def isprime(poly, s, x):
    return not degree(restrict(poly, s, x)) and all(
        degree(restrict(poly, s ^ i, x & ~i)) for i in bits(s))


def merged(layer):
    """Group equal keys before thresholding, independent of hash values."""
    key = itemgetter(0)
    layer.sort(key=key)
    for pattern, group in groupby(layer, key):
        yield pattern, sum((mass for _, mass in group), Fraction())


def listing(n, monomials, t, *, offset=2):
    """Return (prime list in width and mask order, operation counts)."""
    poly = frozenset(monomials)
    if not (0 <= t <= n and all(0 <= m < 1 << n for m in poly)):
        raise ValueError("monomial or width out of range")
    require(offset in (2, 3, 4), 'offset')
    H = max(degree(poly), 1)+offset
    # Local dictionaries have polynomially many entries. The global
    # layers and output can be exponentially large, so use sorted batches.
    layers = [[] for _ in range(t+1)]
    layers[0].append(((0, 0), Fraction(1)))
    results = []
    keep = []
    dropped = 0
    updates = 0
    for k, layer in enumerate(layers):
        require(sum(m for _, m in layer) <= H**k, "incoming score")
        count = 0
        for (s, x), mass in merged(layer):
            if 2*mass*(H+1)**t < H**k:
                dropped += 1
                continue
            count += 1
            reduced = restrict(poly, s, x)
            if not degree(reduced):
                if isprime(poly, s, x):
                    results.append((s, x))
                continue
            if k == t:
                continue
            for (u, v), payment in local(reduced, offset).items():
                require(not u & s and not v & ~u and 1 <= u.bit_count() <= 3*(5-offset),
                        "invalid new pins")
                target = k+u.bit_count()
                if target > t:
                    continue
                extra = mass*payment
                updates += 1
                layers[target].append(((s | u, x | v), extra))
        keep.append(count)
        require(count <= 2*(H+1)**t, "layer bound")
        layer.clear()
    return results, dict(retained=keep, dropped=dropped, updates=updates)


def without_merging(poly, t):
    H = degree(poly)+2
    todo = [(0, 0, Fraction(1))]
    out = set()
    while todo:
        s, x, m = todo.pop()
        k = s.bit_count()
        if k > t or 2*m*(H+1)**t < H**k:
            continue
        f = restrict(poly, s, x)
        if not degree(f):
            if isprime(poly, s, x):
                out.add((s, x))
            continue
        for (u, v), a in local(f).items():
            todo.append((s | u, x | v, m*a))
    return out


def test_case(n, f):
    poly = anf(n, f)
    exact = list(primes(n, f))
    if degree(poly):
        terms = local(poly)
        for pins, ones in exact:
            paid = sum(w for (s, x), w in terms.items() if not s & ~pins and ones & s == x)
            require(paid >= 1, ("uncovered pattern", n, f, pins, ones))
    runs = outputs = drops = 0
    for t in range(n+1):
        got, counts = listing(n, poly, t)
        want = sorted(((s, x) for s, x in exact if s.bit_count() <= t),
                      key=lambda p: (p[0].bit_count(), p))
        require(got == want, ("enumeration", n, f, t, got, want))
        runs += 1
        outputs += len(got)
        drops += counts["dropped"]
    return runs, outputs, drops


def nested():
    # Six disjoint conjunctions serve as small variables
    # of the compressed truth table. The degree-six exterior coefficient
    # contains a degree-five coefficient. Neither has a zero singleton.
    groups = [6, 1, 5, 1, 5, 1]
    blocks = [((1 << n)-1) << sum(groups[:i]) for i, n in enumerate(groups)]
    Z, c, X, b, Y, y = [1 << i for i in range(6)]
    collapsed = [c | Z, c, c | b | X, c | b | Y, c | b | y]
    poly = [sum(m for i, m in enumerate(blocks) if key >> i & 1) for key in collapsed]
    exact = set()
    for s, x in primes(6, table(6, collapsed)):
        # Expanding an AND set to zero chooses one zero in that group.
        pins = sum(m for i, m in enumerate(blocks) if x >> i & 1)
        choices = [list(bits(m)) for i, m in enumerate(blocks) if (s ^ x) >> i & 1]
        for zero in product(*choices):
            exact.add((pins | sum(zero), pins))
    require(all(isprime(poly, s, x) for s, x in exact), "nested truth table")
    sizes = {}
    for offset in (4, 3, 2):
        cover = local(poly, offset)
        cost = sum(w/(7+offset)**s.bit_count() for (s, _), w in cover.items())
        least = min(sum(w for (u, v), w in cover.items() if not u & ~s and x & u == v)
                    for s, x in exact)
        require(least >= 1 and cost <= 1, "nested charges")
        sizes[str(offset)] = dict(terms=len(cover), max_width=max(s.bit_count() for s, _ in cover),
                                  cost=str(cost), least_covered=str(least))
    require(sizes["2"]["max_width"] > 3, "nested charge lost")
    got, info = listing(sum(groups), poly, 4)
    want = sorted(((s, x) for s, x in exact if s.bit_count() <= 4),
                  key=lambda p: (p[0].bit_count(), p))
    require(got == want, "nested enumeration")
    return dict(number=len(exact), through_four=len(got), costs=sizes, **info)


def collisions():
    # Integers with these bit positions have one residue at a fixed
    # width modulo 2^61 - 1, the numeric hash modulus on 64-bit CPython.
    def spaced(a):
        return [[1 << (61*(i*a+j)) for j in range(a)] for i in range(a)]

    def want(rows):
        return [(sum(choice), 0) for choice in product(*rows)]

    rows = spaced(4)
    got, counts = listing(61*15+1, [sum(row) for row in rows], 4)
    require(got == sorted(want(rows)), "spaced XOR")
    masks = want(spaced(6))
    require(all(s % (2**61-1) == 6 for s, _ in masks), "residues")
    if sys.hash_info.modulus == 2**61-1:
        require(all(hash(p) == hash(masks[0]) for p in masks), "collision")
    pending = [(p, Fraction(1, 3)) for p in masks]
    pending.extend((p, Fraction(2, 3)) for p in reversed(masks))
    require(list(merged(pending)) == [(p, 1) for p in sorted(masks)], "collision batch")
    return dict(stride=61, full_output=len(got), equal_residue_keys=len(masks),
                batch_updates=len(pending), **counts)


def integer_margins():
    for d in range(3, 2049):
        both = min(rate(d), Fraction(1, 2)-rate(d))
        require(d*rate(d-1) + d*(d-1)*both/(2*(d+2)) <= 2, "discounted budget")
    for h in range(2, 129):
        for u in range(1, h+1):
            for l in (3, 4):
                R = min(2*u, u+l)
                require(R*R*h <= u*(h+l)**2, "refinement")
    return dict(max_degree=2048, max_exterior_degree=128)


def verify():
    rng = Random(8391)
    runs = outputs = drops = 0
    ncases = [2, 4, 16, 256, 128, 48, 10]
    for n, cases in enumerate(ncases):
        for i in range(cases):
            v = i if n <= 3 else rng.getrandbits(1 << n)
            a, b, c = test_case(n, v)
            runs += a
            outputs += b
            drops += c
    poly = frozenset({15})
    correct, _ = listing(4, poly, 4)
    correct = set(correct)
    wrong = without_merging(poly, 4)
    require(correct - wrong == {(15, 15)} and wrong <= correct, "merging control")
    groups = []
    for a in range(2, 5):
        poly = [(2**a-1) << (i*a) for i in range(a)]
        got, info = listing(a*a, poly, a)
        require(len(got) == a**a and all(x == 0 for _, x in got), "attained example")
        groups.append(dict(blocks=a, primes=len(got), **info))
    # All eighty flips are needed. A literal expansion at the new origin
    # would already have to handle the highest product with 2^80 terms.
    B = (1 << 80)-1
    poly = [B] + [B ^ i for i in bits(B)]
    require(not listing(80, poly, 1)[0], "sparse origin")
    return dict(truth_tables=ncases, checks=runs, prime_patterns=outputs,
                discarded=drops, lost_without_merging=sorted(correct-wrong),
                independent_blocks=groups, simultaneous_flips=80,
                nested=nested(), margins=integer_margins(), collisions=collisions())


if __name__ == "__main__":
    data = json.dumps(verify(), sort_keys=True, indent=2)+"\n"
    out = Path(__file__).with_suffix(".json")
    if sys.argv[1:] == ["--write"]:
        out.write_text(data)
    require(out.read_text() == data, "stale enumeration certificate")
    print(data, end="")
