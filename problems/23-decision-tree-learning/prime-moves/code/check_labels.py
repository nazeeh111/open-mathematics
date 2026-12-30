"""Check the label version directly on truth tables and every control restriction.

Uses exact local prime sets and graph search with the prescribed extra data
pins. No label or path information from this script is given to the learner.
"""
from collections import Counter
from check_all import cube, functions
from moves import learn, sweep
from primes import bits, one, subsets
from trees import verify


def local(yes, data, a):
    return {x for x in subsets(data) if x and yes(a | x)
            and all(not yes(a | (x ^ i)) for i in bits(x))}


def connected(yes, c, source, target):
    a, d = source
    z, e = target
    assert not (a | z) & ~c and not c & (d | e)
    # Check the exact face. A word is live if the extreme data values differ.
    live = {v for v in subsets(c)
            if a & z & v == a & z and v | a | z == a | z
            and not yes(v | (d & e)) and yes(v | d | e)}
    todo = {a} & live
    while todo:
        v = todo.pop()
        if v == z:
            return True
        live.remove(v)
        todo.update(t for t in live if v & t in (v, t))
    return False


def reach(yes, c, sections, source):
    names = source[1]
    for a, primes in sections.items():
        for d in primes:
            if connected(yes, c, source, (a, d)):
                names |= d
    return names


def stable(c, sections, source, b):
    a, d = source
    return {t for t in subsets(c ^ a)
            if all(d in sections[a | x] for x in subsets(t) if x.bit_count() <= b)}


def restricted(global_primes, fixed, high):
    # Minimize the surviving projections by strict inclusion.
    family = {x & ~fixed for x in global_primes if x & fixed & ~high == 0}
    return {x for x in family if all(y == x or y & x != y for y in family)}


def placement(yes, full, c, primes, stats):
    data = full ^ c
    sections = {a: local(yes, data, a) for a in subsets(c)}
    source = {p: (p & c, p & data) for p in primes if p & data}
    bounds = {p: reach(yes, c, sections, x) for p, x in source.items()}
    safe = {(p, b): stable(c, sections, x, b) for p, x in source.items() for b in (1, 2)}
    for p, x in source.items():
        a, d = x
        assert d in sections[a]
        for b in (1, 2):
            seen = p
            for q in primes:
                if (q & ~p).bit_count() <= b:
                    seen |= q
            assert c & ~seen in safe[p, b]
            stats["unseen_sets"] += 1
        for q, z in source.items():
            if q == p:
                continue
            parts = [t & side for t in sweep(primes, p, q) for side in (p, q) if t & side]
            if all(2*(t & c).bit_count() < t.bit_count() for t in parts):
                assert connected(yes, c, x, z)
                stats["connected_prices"] += 1

    for fixed in subsets(c):
        free = c ^ fixed
        for high in subsets(fixed):
            stats["faces"] += 1
            labels = {a: sections[a | high] for a in subsets(free)}
            for r in restricted(primes, fixed, high):
                if not r & data:
                    continue
                first = (r & free, r & data)
                new = reach(lambda y: yes(high | y), free, labels, first)
                lifts = [p for p in source if p & ~high == r]
                assert lifts
                for p in lifts:
                    assert not new & ~bounds[p]
                    for b in (1, 2):
                        assert stable(free, labels, first, b) <= safe[p, b]
                    stats["lifts"] += 1
                    stats["partial_high"] += int(p & high != high)
    stats["placements"] += 1


def strict_example():
    # p x, q y z, h y, p q, q r. Positions p,q,h,r are controls.
    primes = {17, 98, 36, 3, 10}
    values = [one(primes, x) for x in range(128)]
    yes = values.__getitem__
    assert cube(values)[0] == primes
    c, data = 15, 112
    sections = {a: local(yes, data, a) for a in subsets(c)}
    assert max(len({i for d in ds for i in bits(d)}) for ds in sections.values()) == 2

    def pair(label):
        return (reach(yes, c, sections, label).bit_count(),
                max(x.bit_count() for x in stable(c, sections, label, 1)))

    labels = {(p & c, p & data) for p in primes if p & data}
    for label in labels:
        width, remaining = pair(label)
        assert width <= 2 or remaining == 0
    extra = (5, 16)
    assert extra not in labels and 16 in sections[5]
    assert pair(extra)[0] == 3 and pair(extra)[1] >= 1
    assert connected(yes, c, extra, (2, 96))
    stats = Counter()
    placement(yes, 127, c, primes, stats)
    tree = learn(yes, 7, 4, 2, 1, 0, direct=False)
    print("global starts", sorted(pair(label) for label in labels))
    print("local exception", pair(extra), "depth and leaves", verify(tree, 7, yes))
    print("seven-bit checks", dict(sorted(stats.items())))


if __name__ == "__main__":
    counts = Counter()
    for n in range(5):
        full = (1 << n) - 1
        for v in functions(n):
            global_primes = cube(v)[0]
            for c in subsets(full):
                placement(v.__getitem__, full, c, global_primes, counts)
    assert counts["placements"] == 2880
    print("through four bits", dict(sorted(counts.items())))
    strict_example()
