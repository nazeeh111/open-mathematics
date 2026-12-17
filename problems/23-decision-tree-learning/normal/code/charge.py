"""A signed charging test for maximum binary monomials.

Exhaust all truth tables through four bits.  Use full enumeration of
monochromatic subcubes on additional higher-degree functions, including
three pointed tests for indispensable terms in the charging proof.
"""
from collections import Counter
from functools import lru_cache
from math import isqrt
from pathlib import Path
from random import Random
import json
import sys


def require(p, what):
    if not p:
        raise ValueError(what)


def bits(w):
    while w:
        i = w & -w
        yield i
        w ^= i


def subsets(mask):
    v = mask
    while True:
        yield v
        if not v:
            break
        v = (v-1) & mask


@lru_cache(None)
def faces(n):
    # The immediate supercubes are obtained by releasing one fixed bit.
    masks = {}
    universe = (1 << n)-1
    for s in range(1 << n):
        for x in subsets(s):
            masks[s, x] = sum(1 << (x | v) for v in subsets(universe ^ s))
    return tuple((s, x, f, tuple(masks[s ^ i, x & ~i] for i in bits(s)))
                 for (s, x), f in masks.items())


def primes(n, y):
    # A supercube of a nonempty monochromatic face which is also
    # monochromatic necessarily has the very same label.
    for s, x, f, larger in faces(n):
        if (y & f) in (0, f) and all((y & g) not in (0, g) for g in larger):
            yield s, x


def table(n, coeffs):
    # Interpret ANF directly, without solving for the faces.
    t = 0
    for x in range(1 << n):
        if sum((x & a) == a for a in coeffs) & 1:
            t |= 1 << x
    return t


def anf(n, f):
    v = [(f >> x) & 1 for x in range(1 << n)]
    for j in range(n):
        for x in range(1 << n):
            if x & (1 << j):
                v[x] ^= v[x ^ (1 << j)]
    return [x for x in range(1 << n) if v[x]]


def weights(d):
    t = isqrt(d-1)+1
    q = t+d

    def active(r):
        return min(t, max(2, t+2-r))

    # Units of 1/(2t). 'extra' counts possible two-pin extensions.
    def inactive(r):
        return 2*t if r >= t else 2*t-active(r+1)

    def bonus(r):
        return 0 if r >= t else active(r+1)

    price = {}
    for r in range(1, d+1):
        a, b, c = active(r), inactive(r), bonus(r)
        extra = (4 if r == 1 else 2*r)*c
        require((a+b)*q + extra <= (2*t+2)*q, "single-index price")
        price[r] = a, b, c
    require(d*(2*t+2) <= 2*t*q, "complete price")
    return t, q, price


def setup(n, f, big):
    d = big.bit_count()
    t, q, price = weights(d)
    u = anf(n, f)
    shift = sum(i for i in bits(big) if (big ^ i) in u)
    shifted = sum(1 << x for x in range(1 << n) if (f >> (x ^ shift)) & 1)
    cs = {}
    for m in anf(n, shifted):
        cs.setdefault(big & ~m, []).append(m & ~big)
    require(cs[0] == [0], "maximum term")
    info = []
    for i in bits(big):
        require(0 not in cs.get(i, []), "offset removal")
        F = min((v for v in cs if v & i), key=int.bit_count, default=big)
        r = F.bit_count()
        W = max(cs[F], key=int.bit_count) if r < t else 0
        require(W.bit_count() <= r, "outside degree")
        info.append((i, r, W, *price[r]))
    return info, shift, t, q


def audit(n, f, stats):
    terms = anf(n, f)
    d = max(map(int.bit_count, terms), default=0)
    ps = list(primes(n, f))
    q = max(1, d+isqrt(d-1)+1) if d else 1
    require(sum(q**(n-s.bit_count()) for s, _ in ps) <= q**n, "Kraft mass")
    stats["tables"] += 1
    stats["primes"] += len(ps)
    if d < 3:
        return
    for big in terms:
        if big.bit_count() != d:
            continue
        info, shift, t, Q = setup(n, f, big)
        require(q == Q, "degree")
        stats["root_choices"] += 1
        for s, x0 in ps:
            x = s & (x0 ^ shift)
            total = extra = bad_cost = 0
            for i, r, w, a, b, bonus in info:
                if not s & i:
                    continue
                total += a if x & i else b
                if (not x & i or r == 1) and s & w:
                    extra += bonus
                # Control. Increasing the residual requirement from p_(r+1)
                # to p_r reduces the amount credited for a zero pin.
                if not x & i and r < t and not s & w:
                    bad_cost += a-bonus
            require(total+extra >= 2*t, ("missed prime", n, f, s, x0))
            stats["claims"] += 1
            if total < 2*t:
                stats["fails_without_bonus"] += 1
            if total+extra-bad_cost < 2*t:
                stats["fails_with_wrong_index"] += 1


def verify():
    rng = Random(34031)
    small = Counter()
    large = Counter()
    for n in range(5):
        for f in range(1 << (1 << n)):
            audit(n, f, small)
    for n, cases in ((5, 256), (6, 128), (7, 32), (8, 24), (9, 12)):
        for _ in range(cases):
            audit(n, rng.getrandbits(1 << n), large)
    pointed = []
    for terms in ((31, 30 | 32), (31, 28 | 32 | 64), (31, 28, 24)):
        t = Counter()
        audit(7, table(7, terms), t)
        pointed.append(dict(terms=terms, counts=dict(t)))
    require(all(x["counts"].get("fails_without_bonus", 0) for x in pointed[:2]),
            "two kinds of bonuses")
    require(pointed[2]["counts"].get("fails_with_wrong_index", 0), "residual index")
    for d in range(3, 1025):
        weights(d)
    return dict(exhaustive=small, sampled=large, controls=pointed, price_max_degree=1024)


if __name__ == "__main__":
    data = json.dumps(verify(), sort_keys=True, indent=2)+"\n"
    out = Path(__file__).with_suffix(".json")
    if sys.argv[1:] == ["--write"]:
        out.write_text(data)
    require(out.read_text() == data, "stale charging certificate")
    print(data, end="")
