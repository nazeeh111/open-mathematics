"""Independent checks of the full-block bound and the sharp constant.

The census uses cell cardinalities and subcubes, without constructing
binary polynomials or assuming any particular readout. Examples of the
costly greedy strategy also have very short alternative decision trees.
"""
from collections import Counter
from fractions import Fraction
from itertools import product
import sys

from learn import bits, require, save, subsets


def worst(w):
    """Rational form of the coefficient in the bound."""
    k = w//2
    return Fraction((w-k)*(k+1)**(k+1), k**k)


def coefficient(limit):
    for w in range(1, limit+1):
        k = w//2
        rates = [Fraction((w-i)*(k+1)**(i+1), k**i) for i in range(w)]
        require(max(rates) == rates[k] == worst(w) <= w*w, "coefficient", w)
    return {str(w): str(worst(w)) for w in [1, 2, 3, 4, 5, 8, 16, 32, limit]}


def support(terms, x):
    out = 0
    for p, a in terms:
        if x & p == a:
            out |= p
    return out


def census():
    # A width-two term on three coordinates occupies two or four
    # points, or eight for the empty conjunction. Count all sets with
    # at most two matches. Multiplicities only make the bound looser.
    X = range(8)
    rules = [(p, a) for p in X if p.bit_count() <= 2 for a in subsets(p)]
    matches = [tuple(x for x in X if (x & p) == a) for p, a in rules]
    blocks = [(B, sum(1 << (x | s) for s in subsets(B)))
              for B in range(1, 8) for x in X if not x & B]
    caps = Counter()
    atoms = {}
    histogram = Counter()
    total = opportunities = 0
    best = {}
    seen = [0]*8
    used = []

    def visit(start):
        nonlocal total, opportunities
        total += 1
        terms = [rules[j] for j in used]
        w = max([p.bit_count() for p, _ in terms]+[1])
        t = max(seen)
        cells = {}
        for x in X:
            profile = tuple(j for j in used if x in matches[j])
            cells[profile] = cells.get(profile, 0) | 1 << x
        atom = tuple(sorted(cells.values()))
        if atom not in atoms:
            # Some readout has odd parity on a face iff at least
            # one fiber has odd cardinality there.
            poss = [any((face & s).bit_count() & 1 for s in atom)
                    for _, face in blocks]
            pack = []
            for x in X:
                available = [B for hit, (B, face) in zip(poss, blocks)
                             if hit and (face >> x) & 1]
                reach = {0}
                for B in available:
                    reach |= {m | B for m in reach if not m & B}
                pack.append(max(r.bit_count() for r in reach))
            atoms[atom] = poss, max(pack)
        poss, upto = atoms[atom]
        # Independently find a corner where ONE simultaneous set of
        # true terms covers the face. Taking a union over corners
        # before this test would be unsound.
        cover = [support(terms, x) for x in X]
        for (B, face), hit in zip(blocks, poss):
            exists = any((B & ~cover[x]) == 0 for x in X if (face >> x) & 1)
            require(hit == exists, "fiber parity", terms, B, face)
            opportunities += hit
        require(upto <= worst(w)*t, "packing", terms)
        label = f"w={w} t={t}"
        best[label] = max(best.get(label, 0), upto)
        caps[label] += 1
        histogram[len(used)] += 1
        for j in range(start, len(rules)):
            if all(seen[x] < 2 for x in matches[j]):
                for x in matches[j]:
                    seen[x] += 1
                used.append(j)
                visit(j+1)
                used.pop()
                for x in matches[j]:
                    seen[x] -= 1

    visit(0)
    return dict(families=total, types=dict(caps), terms=dict(histogram),
                faces_each=len(blocks), hits=opportunities,
                partitions=len(atoms), best=best)


def colors(n, k):
    """Check the exact isolation count by enumerating all color tables."""
    tables = 0
    for size in range(1, n+1):
        for q in range(1, k+1):
            counts = [0]*size
            for c in product(range(q), repeat=size):
                tables += 1
                for i in range(size):
                    counts[i] += c[0] not in c[1:i+1]
            for i, r in enumerate(counts):
                require(r == q**(size-i)*(q-1)**i, "isolation", size, q, i)
    return tables


def greedy(groups, w):
    """Each group is a list of negative-selector masks.

    The positive selector is shared within a group. Give every term r
    distinct private ones. XOR the indicators that a whole group fires.
    """
    k = w//2
    r = w-k-1
    require(r > 1)
    count = list(map(len, groups))
    for i, masks in enumerate(groups):
        require(all(a < 2**i and a.bit_count() <= k for a in masks))
        require(set(bits((1 << i)-1)) <= set(masks), "missing predecessor")
    b = len(groups)
    for i in range(b):
        d = [1+r*count[j]+j-i for j in range(i, b)]
        require(d[0] == max(d) and d.count(d[0]) == 1, "unique top block")
    overlap = 0
    readout = []
    for x in range(1 << b):
        raw = [sum((a & x) == 0 for a in ms) if x >> i & 1 else 0
               for i, ms in enumerate(groups)]
        overlap = max(overlap, sum(raw))
        full = [i for i, v in enumerate(raw) if v == count[i]]
        require(full == ([] if x == 0 else [min(bits(x)).bit_length()-1]))
        readout.append(sum(raw))
    n = b + r*sum(count)
    require(n <= overlap*worst(w), "greedy bound")
    return dict(n=n, w=w, multiplicities=count, cover=overlap,
                greedy_bits=n, log_leaf_lower=n-b, alternative_depth=b+r*count[0],
                active_counts=readout)


def small_greedy():
    # Independently expand the 2-group example by subset inversion,
    # then actually branch on every input in each maximum block.
    groups = [[0, 0, 0], [1, 0]]
    record = greedy(groups, 5)
    n = record["n"]

    def target(x):
        a = x & 1 and x & 0b11111100 == 0b11111100
        b = not x & 1 and x & 2 and x & 0b111100000000 == 0b111100000000
        return int(bool(a) ^ bool(b))

    def split(mask, values):
        table = [target(values | a) for a in range(1 << n) if not a & mask]
        names = [a for a in range(1 << n) if not a & mask]
        if len(set(table)) == 1:
            return 1, 0, ()
        for j in bits(len(table)-1):
            for u in range(len(table)):
                if u & j:
                    table[u] ^= table[u ^ j]
        d = max(a.bit_count() for a, bit in zip(names, table) if bit)
        tops = [a for a, bit in zip(names, table) if bit and a.bit_count() == d]
        require(len(tops) == 1, "unique highest monomial")
        B, = tops
        rows = [split(mask | B, values | a) for a in subsets(B)]
        return sum(row[0] for row in rows), d+max(row[1] for row in rows), tops

    leaves, height, tops = split(0, 0)
    require(height == n and leaves >= 1 << record["log_leaf_lower"])
    return dict(**record, leaves=leaves, root=tops)


if __name__ == "__main__":
    save(dict(coefficient=coefficient(128), exhaustive=census(), tables=colors(7, 5),
              greedy=small_greedy()), "blocks.json", sys.argv[1:])
