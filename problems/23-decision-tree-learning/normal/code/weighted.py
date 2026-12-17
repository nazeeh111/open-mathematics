"""List both signs of short prime certificates of a sparse binary polynomial.

Monomials are nonnegative integer masks, with 0 for the constant one.
Patterns are (pinned coordinates, their one-bits). Only standard Python
and exact rational arithmetic are used.
"""
from collections import defaultdict
from fractions import Fraction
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


def local(poly, H):
    """Nonnegative weights on patterns of at most three bits."""
    B = leading(poly, -1)
    I, d = list(bits(B)), B.bit_count()
    require(d > 0 and d+4 <= H, "local budget")
    if d <= 2:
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

    def extend(pin, val, side, amt):
        if degree(side):
            for bit in bits(leading(side, -1)):
                require(not pin & bit, "outside bit reused")
                out[pin | bit, val] += amt
                out[pin | bit, val | bit] += amt

    for i in I:
        z = off & i
        out[i, z] += 1 if rank[i] == d else 1-b[i]
        out[i, z ^ i] += b[i]
        if rank[i] < d:
            require(b[i]*degree(first[i]) <= Fraction(4, 3), "initial price")
            extend(i, z, first[i], b[i])
        if rank[i] == 1:
            extend(i, z ^ i, first[i], b[i])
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
    require(sum(w / H**s.bit_count() for (s, _), w in out.items()) <= 1, "local cost")
    return out


def isprime(poly, s, x):
    return not degree(restrict(poly, s, x)) and all(
        degree(restrict(poly, s ^ i, x & ~i)) for i in bits(s))


def listing(n, monomials, t):
    """Return (set of prime patterns, operation counts)."""
    poly = frozenset(monomials)
    if not (0 <= t <= n and all(0 <= m < 1 << n for m in poly)):
        raise ValueError("monomial or width out of range")
    H = max(degree(poly), 1)+4
    layers = [defaultdict(Fraction) for _ in range(t+1)]
    layers[0][0, 0] = Fraction(1)
    results = set()
    keep = []
    dropped = 0
    updates = 0
    for k, layer in enumerate(layers):
        require(sum(layer.values()) <= H**k, "incoming score")
        count = 0
        for (s, x), mass in layer.items():
            if 2*mass*(H+1)**t < H**k:
                dropped += 1
                continue
            count += 1
            reduced = restrict(poly, s, x)
            if not degree(reduced):
                if isprime(poly, s, x):
                    results.add((s, x))
                continue
            if k == t:
                continue
            for (u, v), payment in local(reduced, H).items():
                require(not u & s and not v & ~u and 1 <= u.bit_count() <= 3,
                        "invalid new pins")
                target = k+u.bit_count()
                if target > t:
                    continue
                extra = mass*payment
                updates += 1
                layers[target][s | u, x | v] += extra
        keep.append(count)
        require(count <= 2*(H+1)**t, "layer bound")
        layer.clear()
    return results, dict(retained=keep, dropped=dropped, updates=updates)


def without_merging(poly, t):
    H = degree(poly)+4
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
        for (u, v), a in local(f, H).items():
            todo.append((s | u, x | v, m*a))
    return out


def test_case(n, f):
    poly = anf(n, f)
    exact = list(primes(n, f))
    if degree(poly):
        terms = local(poly, degree(poly)+4)
        for pins, ones in exact:
            paid = sum(w for (s, x), w in terms.items() if not s & ~pins and ones & s == x)
            require(paid >= 1, ("uncovered pattern", n, f, pins, ones))
    runs = outputs = drops = 0
    for t in range(n+1):
        got, counts = listing(n, poly, t)
        want = {(s, x) for s, x in exact if s.bit_count() <= t}
        require(got == want, ("enumeration", n, f, t, got ^ want))
        runs += 1
        outputs += len(got)
        drops += counts["dropped"]
    return runs, outputs, drops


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
                independent_blocks=groups, simultaneous_flips=80)


if __name__ == "__main__":
    data = json.dumps(verify(), sort_keys=True, indent=2)+"\n"
    out = Path(__file__).with_suffix(".json")
    if sys.argv[1:] == ["--write"]:
        out.write_text(data)
    require(out.read_text() == data, "stale enumeration certificate")
    print(data, end="")
