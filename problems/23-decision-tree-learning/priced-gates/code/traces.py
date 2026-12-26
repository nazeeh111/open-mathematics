"""Check the transfer across temporary mergers by independent section tables.

Start with every increasing function on four relevant inputs. Take all
witnessed subsets of its two prime lists with full active support. Check
every prime level with known immediate children after closure. Compare to
all actual module partitions that can be present at the relevant level.
Also add one genuine unmentioned variable to compatible examples.
"""
from collections import Counter
from itertools import combinations, product
from functools import cache
import json

from budget import bits, demand
from census import tables
from sandwich import hierarchy, inside, lists, missing_mix, quotient, union


def sets(s):
    y = s
    while True:
        yield y
        if not y:
            return
        y = (y-1) & s


@cache
def primes(u, truth):
    out = [[], []]
    for p in sets(u):
        b = (truth >> p) & 1
        s = p if b else u ^ p
        if all((truth >> (p ^ i)) & 1 != b for i in bits(s)):
            out[b].append(s)
    return lists(out)


def domain(pair):
    return union(pair[1])


def witnessed(p, q):
    return all(any(y & z == i for z in q) for y in p for i in bits(y))


def subfamilies(rows):
    for k in range(1, len(rows)+1):
        for subset in combinations(rows, k):
            if union(subset) == 15:
                yield subset


def complete(pair):
    u = domain(pair)
    return all(any(a & x == a for a in pair[1]) or
               any(not b & x for b in pair[0]) for x in sets(u))


@cache
def modules(u, truth):
    """Ignore constant columns and compare all others word for word."""
    family = {}
    for v in sets(u):
        if not v:
            continue
        active = set()
        for z in sets(u ^ v):
            if ((truth >> z) & 1) != ((truth >> (z | v)) & 1):
                active.add(tuple((truth >> (z | x)) & 1 for x in sets(v)))
        if len(active) == 1:
            family[v] = next(iter(active))
    return family


def partitions(u, permitted):
    if not u:
        yield ()
        return
    i = u & -u
    for v in permitted:
        if (v & i) and not (v & ~u):
            for tail in partitions(u ^ v, permitted):
                yield (v,) + tail


def compare(u, truth, partial, counts):
    family = modules(u, truth)
    if any(missing_mix(partial, m & 15) for m in family if m & 15):
        return
    counts["passes"] += 1
    tree = hierarchy(partial, 15)
    for area, (children, full) in tree.items():
        if not children or full:
            continue
        if not all(complete(inside(partial, c)) for c in children):
            continue
        for big in family:
            if area & ~big:
                continue
            for parts in partitions(big, family):
                if any(not area & ~m for m in parts):
                    continue
                # The least true formula node containing area has precisely
                # these children in this comparison. Ignore untouched ones.
                used = []
                for c in children:
                    met = tuple(m for m in parts if m & c)
                    demand(met and all(not m & ~c for m in met), "incomplete true child")
                    used.append(met[0])
                    if len(met) > 1:
                        counts["mergers"] += 1
                    pair = inside(partial, c)
                    local = sum(1 << x for x in sets(c)
                                if any(p & ~x == 0 for p in pair[1]))
                    for m in met:
                        demand(modules(c, local).get(m) == family[m], "changed section")
                demand(len(used) == len(set(used)), "reused representative")
                counts["comparisons"] += 1
                counts["simultaneous"] += int(any(m & ~15 for m in parts))
                counts["open"] += int(not complete(quotient(inside(partial, area), children)))


def cases():
    stats = Counter()
    extra = Counter()
    families = []
    small = tables(4)
    for t in small:
        rows = primes(15, t)
        if domain(rows) != 15:
            continue
        stats["functions"] += 1
        for neg, pos in product(*map(subfamilies, rows)):
            if not witnessed(pos, neg) or not witnessed(neg, pos):
                continue
            pair = neg, pos
            stats["proposals"] += 1
            compare(15, t, pair, stats)
            families.append((t, pair))
    # The extended target restricts at zero to t; use the partial lists
    # only when they remain genuine prime subsets for the extended target.
    for t, pair in families:
        for v in small:
            if v == t or t & ~v:
                continue
            if any((v >> (15 ^ q)) & 1 for q in pair[0]):
                continue
            g = (v << 16) | t
            full = primes(31, g)
            demand(all(set(s) <= set(q) for s, q in zip(pair, full)), "extension")
            extra["proposals"] += 1
            compare(31, g, pair, extra)
    demand(stats["functions"] == 114 and stats["mergers"] > 0 and
           extra["simultaneous"] > 0, "vacuous structural check")
    return dict(four=stats, extensions=extra)


if __name__ == "__main__":
    print(json.dumps(cases(), sort_keys=True, indent=2))
