"""Exact small-cube checks and an executable maximal-monomial search.

The state-space check integrates over every choice of X,Y,Z and every
fresh continuation input. The evaluation routine later in this file
instead calls an oracle and never sees the coefficient table.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
import json
import random


def require(statement, *details):
    if not statement:
        raise ValueError(details)


def coeff(values, p):
    """Independent subset transform. Modulus zero means integer arithmetic."""
    a = list(values)
    bit = 1
    while bit < len(a):
        for x in range(len(a)):
            if x & bit:
                a[x] -= a[x ^ bit]
                if p:
                    a[x] %= p
        bit <<= 1
    return {i for i, value in enumerate(a) if value}


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def bisection(table, x, y):
    require(table[x] != table[y])
    # Hybrid search, changing the first half of differing positions.
    while (x ^ y).bit_count() > 1:
        split = list(bits(x ^ y))
        z = x ^ sum(split[:len(split) // 2])
        if table[x] == table[z]:
            x = z
        else:
            y = z
    return x ^ y, x


def exact_law(p):
    """For a given slice compute the distribution of added variables."""
    @lru_cache(None)
    def split(table, x, y):
        bit, anchor = bisection(table, x, y)
        u = tuple(table[j | bit] - table[j & ~bit] for j in range(len(table)))
        if p:
            u = tuple(a % p for a in u)
        require(u[anchor] != 0)
        return [(s | bit, prob) for s, prob in keep(u, anchor)]

    @lru_cache(None)
    def keep(table, x):
        out = Counter()
        for y, v in enumerate(table):
            if table[x] == v:
                out[0] += 1
            else:
                out.update(dict(split(table, x, y)))
        return [(s, F(w, len(table))) for s, w in out.items()]

    @lru_cache(None)
    def start(table):
        out = Counter()
        for x in range(len(table)):
            out.update(dict(keep(table, x)))
        require(sum(out.values()) == len(table))
        return [(s, F(w, len(table))) for s, w in out.items()]

    return start


def maximal(s, supports):
    return s in supports and not any(s != u and s & u == s for u in supports)


def all_states(n, p, abc):
    # A residual derivative at any live state is itself a nonzero
    # polynomial. Use all slice pairs as starting states.
    start = exact_law(p)
    w = 1 << n
    tables = list(product(abc, repeat=w))
    vals = {}
    for tab in tables:
        vals[tab] = (coeff(tab, p), start(tab))

    @lru_cache(None)
    def gain(raws, tab):
        m = max(s.bit_count() for s in raws)
        value = F(0)
        for added, prob in vals[tab][1]:
            size = max((s ^ added).bit_count() for s in raws if s & added == added)
            require(0 <= size <= m)
            value += (m - size) * prob
        return value

    hist = Counter()
    worst = None
    for a, b in product(tables, repeat=2):
        if not (any(a) or any(b)):
            continue
        raws = frozenset(vals[a][0] | vals[b][0])
        m = max(i.bit_count() for i in raws)
        d = max(i.bit_count() for i in coeff(a + b, p))
        drift = (gain(raws, a) + gain(raws, b)) / 2
        require(4 * 2**d * drift >= m, a, b, d, m, drift)
        if m:
            ratio = 2**d * drift / m
            worst = min(worst, ratio) if worst is not None else ratio
        else:
            require(drift == 0)
        hist[(d, m)] += 1
    require(sum(hist.values()) == len(abc)**(2*w) - 1)
    return {"modulus": p, "raw_bits": n, "auxiliary_bits": 1,
            "nonzero_tables": sum(hist.values()),
            "minimum_drift_times_2_to_d_over_m": str(worst),
            "counts_by_d_m": [[*i, k] for i, k in sorted(hist.items())]}


def search(oracle, n, masks, d, levels, seed, p=0):
    rng = random.Random(seed)
    seen = []
    queries = 0
    support = 0
    starts = 0
    weights = 0
    reused = 0

    def derivative(x, z):
        nonlocal queries
        value = 0
        u = support
        while True:
            ans = oracle((x & ~support) | u, z)
            queries += 1
            value += (-1 if (support ^ u).bit_count() % 2 else 1) * ans
            if not u:
                break
            u = (u-1) & support
        return value % p if p else value

    def same(x, y):
        if x != y and not p:
            seen.append(abs(x-y))
        return x == y

    if n == 0 or d == 0:
        return 0, seen, {"queries": 0, "fresh": 0, "retained_steps": 0}
    for _ in range(levels):
        budget = 4 << d
        while budget > 0 and support.bit_count() < d:
            w = 1 << support.bit_count()
            budget -= w
            weights += w
            starts += 1
            z = rng.getrandbits(masks)
            x, y = rng.getrandbits(n), rng.getrandbits(n)
            a, b = derivative(x, z), derivative(y, z)
            fresh = True
            while not same(a, b):
                if not fresh:
                    reused += 1
                fresh = False
                while (x ^ y).bit_count() > 1:
                    diff = x ^ y
                    cut = 0
                    for _ in range(diff.bit_count() // 2):
                        v = diff & -diff
                        diff ^= v
                        cut |= v
                    j = x ^ cut
                    mid = derivative(j, z)
                    if same(a, mid):
                        x, a = j, mid
                    else:
                        y, b = j, mid
                bit = x ^ y
                require(bit and not bit & support)
                support |= bit
                a = (a-b) if x & bit else (b-a)
                if p:
                    a %= p
                require(a)
                if support.bit_count() == d:
                    break
                y = rng.getrandbits(n)
                b = derivative(y, z)
        if support.bit_count() == d:
            break
    require(queries <= 2*weights + ((n-1).bit_length()+2) * (1 << d))
    require(queries <= (10*levels + (n-1).bit_length()+2) * (1 << d))
    require(len(seen) <= d * (1+(n-1).bit_length()))
    return support, seen, {"queries": queries, "fresh": starts, "retained_steps": reused}

def small_primes(top):
    marked = bytearray(top+1)
    for i in range(2, top+1):
        if not marked[i]:
            yield i
            for k in range(2*i, top+1, i):
                marked[k] = 1


def hidden_field():
    # Two disjoint positive width-nine terms and one parity bit. The cell
    # kills both terms and fixes the parity. Expand only the 11 used bits.
    def cell(x, z):
        return int(not (x & 0b11 or z or (x >> 2 & 255).bit_count() % 3))

    values = [cell(x, z) for z in range(2) for x in range(1024)]
    transforms = {p: coeff(values, p) for p in (0, 2, 3, 5)}
    degs = [max(s.bit_count() for s in a) for a in transforms.values()]
    require(degs == [11, 11, 5, 11])
    raw = {s & 1023 for s in transforms[3]}
    frontier = {s for s in raw if maximal(s, raw)}
    require(len(frontier) == 28 and all(s & 3 == 3 for s in frontier))
    # Term 1 uses bit 0 and bits 10..17. Term 2 uses bit 1 and bits 18..25.
    d, n = 5, 26
    seen = Counter()
    data = []
    for seed in range(40):
        first, log, stats = search(cell, n, 1, d, 8, seed)
        require(all(0 < x <= 2**d for x in log))
        primes = [q for q in small_primes(2**d) if any(x % q == 0 for x in log)]
        choices = {q: search(cell, n, 1, d, 8, seed, q)[0] for q in primes}
        check, _, alt = search(cell, n, 1, d, 8, seed, 3)
        require(choices.get(3, first) == check and check in frontier)
        seen.update(primes)
        data.append((first, check, stats["queries"], alt["queries"], alt["retained_steps"]))
    require(any(a != b and a not in frontier for a, b, *_ in data))
    return {"moduli_0_2_3_5_degrees": degs, "valid_mod_three_maxima": len(frontier),
            "seeds": len(data), "integer_wrong_support": sum(a not in frontier for a, *_ in data),
            "retained_successes_mod_three": sum(z[-1] for z in data),
            "primes_tried_by_frequency": sorted(seen.items()),
            "first_four_integer_F3_supports_calls_reuses": data[:4]}


def direct_runs():
    trials = 0
    calls = retained = 0
    for n, masks, p in ((4, 1, 2), (5, 2, 3), (4, 2, 0), (6, 2, 5)):
        for j in range(15):
            rng = random.Random(9000+j)
            values = [rng.randrange(p or 2) for _ in range(1 << (n+masks))]
            full = coeff(values, p)
            d = max(i.bit_count() for i in full)
            raw = {s & ((1 << n) - 1) for s in full}
            def read(x, z):
                return values[x | (z << n)]
            ans, _, stats = search(read, n, masks, d, 6, 2*j, p)
            require(maximal(ans, raw), n, masks, p, j)
            calls += stats["queries"]
            retained += stats["retained_steps"]
            trials += 1
    def unit(x, z):
        return 1
    require(search(unit, 0, 2, 3, 1, 15)[0] == 0)
    require(search(unit, 1, 2, 0, 1, 15)[0] == 0)
    return {"random_tables": trials, "queries": calls, "retained_successes": retained}


if __name__ == "__main__":
    print(json.dumps({"drift": [all_states(3, 2, range(2)), all_states(2, 3, range(3)),
                                all_states(2, 0, range(2))],
                      "oracle": direct_runs(), "hidden_characteristic": hidden_field()},
                     indent=2, sort_keys=True))
