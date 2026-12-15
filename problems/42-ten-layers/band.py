"""Fourth on nine inputs with sparse first and second layers."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product
from pathlib import Path

from check import parse_rows
from filters import representatives, network
from projections import apply, dual, matchings, require
from selection import Selection
from sparse import FIRST, choices
from suffix import chain, outputs, relabel, window


@lru_cache(None)
def samples():
    maps = [tuple(2*j + k for j in perm for k in (0, 1)) + raw
            for perm in permutations(range(2)) for raw in permutations(range(4, 9))]
    found = set()
    reps = []
    for row in matchings(range(9)):
        if len(row) != 3 or row in found or any(e in FIRST for e in row):
            continue
        reps.append(row)
        for f in maps:
            found.add(tuple(sorted(tuple(sorted((f[a], f[b]))) for a, b in row)))
    return reps


CASES = tuple(f"Band9-{j+1}" for j in range(20))


def instance(name):
    reps = samples()
    require(len(reps) == len(CASES), "missing sparse second layer")
    domain = outputs(9, (FIRST, reps[CASES.index(name)]))
    order = chain(domain, 9)
    words = {x for x in relabel(domain, order) if x.bit_count() in (5, 6)}
    f = Selection(9, 5, paired=False)
    for x in sorted(words, key=lambda x: (window(x, 9)[1]-window(x, 9)[0], x)):
        f.constrain(x, 3)
    return f, order, len(words)


def live_sets(n, prefix):
    """Rank six. One variable in each first pair, and the unmatched input if any."""
    first, second = prefix
    for z in range(3):
        for high_ports in combinations(range(n//2), z):
            value = [0]*n
            for k, (a, b) in enumerate(first):
                if k in high_ports:
                    value[a] = -1
                else:
                    value[b] = 1
            live = 0
            for a, b in second:
                if value[a] == value[b] == 0:
                    live += 1
                else:
                    value[a], value[b] = sorted((value[a], value[b]))
            if live <= 1 or (live == 2 and z == 1):
                yield None
                return
            if live == 2:
                s = sum(1 << i for i, v in enumerate(value) if not v)
                require(s.bit_count() == 9, "wrong number of surviving keys")
                yield s


def best(n, families, forbidden=()):
    """Maximize the sum of the numbers of surviving gates, over all matchings."""
    weights = {}
    for i, j in combinations(range(n), 2):
        if (i, j) not in forbidden:
            w = sum((x >> i & 1)*(x >> j & 1) for x in families)
            if w:
                weights[i, j] = w

    @lru_cache(None)
    def optimum(mask):
        if not mask:
            return 0
        bit = mask & -mask
        i = bit.bit_length()-1
        rest = mask-bit
        value = optimum(rest)
        others = rest
        while others:
            b = others & -others
            j = b.bit_length()-1
            others -= b
            if (i, j) in weights:
                value = max(value, weights[i, j]+optimum(rest-b))
        return value

    union = 0
    for x in families:
        union |= x
    result = optimum(union)
    optimum.cache_clear()
    return result


def exception(prefix):
    """Test twelve subdomains directly at the cut, including implicit pins."""
    require(prefix == network(("C01", "C01", "C01", "H00")), "unexpected exception")
    image = outputs(17, prefix)
    families = set()
    for t, b, h in product(range(3), (1, 2), (13, 16)):
        live = [12, 14, h]
        pairs = [(12, 13) if h == 13 else (14, 16)]
        zeros = []
        for j in range(3):
            m = 4*j
            if t == j:
                live.extend((m, m+b))
                pairs.append((m, m+b))
            else:
                zeros.append(m)
                live.extend((m+1, m+2))
        mask = sum(1 << i for i in live)
        ones = ((1 << 17)-1) ^ mask ^ sum(1 << i for i in zeros)
        require(mask.bit_count() == 9 and ones.bit_count() == 6, "bad fixed positions")
        families.add(mask)
        for x in range(512):
            y = ones | sum((x >> i & 1) << j for i, j in enumerate(live))
            if all((y >> a & 1) <= (y >> b & 1) for a, b in pairs):
                require(y in image, "unattainable restricted word")
    require(len(families) == 12 and best(17, families) == 40, "exceptional matching")
    prices = (0, 4, 4, 0)*3 + (6, 2, 6, 0, 2)
    require(sum(prices) == 40, "price sum")
    for i, j in combinations(range(17), 2):
        weight = sum((s >> i & 1)*(s >> j & 1) for s in families)
        require(weight <= prices[i]+prices[j], "edge price bound")


def controls():
    for n in (4, 6, 8):
        for j in (1, 2, 3):
            sets = {sum(1 << i for i in range(n) if (x+i) % (j+1)) for x in range(n)}
            for forbidden in ((), FIRST):
                ref = max(sum((x >> a & 1)*(x >> b & 1)
                              for a, b in row for x in sets)
                          for row in matchings(range(n)) if not set(row) & set(forbidden))
                require(best(n, sets, forbidden) == ref, "matching DP")

    full = choices(reflect=False)
    rows = (Path(__file__).resolve().parent/"networks/two-four.txt").read_text().splitlines()
    require(len(full) == len(rows) == 12, "rank-four upper cases")
    for rep, data in zip(full, rows):
        net = tuple(map(tuple, parse_rows(data.split("|"), 9, 7)))
        require(net[:2] == (FIRST, rep), "fourth-rank opening")
        for x in range(512):
            result = apply(net, [(x >> i) & 1 for i in range(9)])
            require(result[3] == (x.bit_count() >= 6), "fourth-rank witness")


def audit():
    controls()
    require(len(samples()) == 20, "rank-four enumeration")
    for n, expected in ((17, (1145, 72, 1)), (18, (777, 45, 0))):
        tally = Counter()
        for i, key in enumerate(representatives(n)[1], 1):
            prefix = network(key)
            for q in (prefix, dual(prefix, n)):
                sets = set(live_sets(n, q))
                if None in sets:
                    tally["direct"] += 1
                elif best(n, sets, q[1]) < 4*len(sets):
                    tally["third"] += 1
                else:
                    require((n, i) == (17, 311), "uncovered rank-six case")
                    exception(q)
                    tally["extra"] += 1
        require(tuple(tally[k] for k in ("direct", "third", "extra")) == expected,
                "wrong rank-six counts")
        print(n, "wire rank-six filters, including both orientations", dict(tally), flush=True)


if __name__ == "__main__":
    audit()
