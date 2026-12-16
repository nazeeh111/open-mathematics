"""Checks for a free input with four layers left and a single endpoint contact."""
from itertools import combinations
from pinlast import restrict
from filters import network, representatives
from projections import apply, errors, read, require, sorts


def copies(n, prefix, k):
    """All exact projections of one coordinate after fixing k others."""
    old = (1 << n)-1
    memo = {}

    def value(word):
        if word not in memo:
            cut = apply(prefix, [(word >> j) & 1 for j in range(n)])
            memo[word] = sum(b << j for j, b in enumerate(cut))
        return memo[word]

    for pin in combinations(range(n), k):
        fixed = sum(1 << j for j in pin)
        free = [1 << j for j in range(n) if j not in pin]
        ones = fixed
        while True:
            for x in free:
                # Minimum with the bit set and maximum with it clear.
                signals = value(ones | x) & ~value((old ^ fixed ^ x) | ones)
                if signals:
                    yield fixed, ones, x, signals
            if not ones:
                break
            ones = (ones-1) & fixed


def single(key, j):
    initial, second = network(key)
    ports = {e[j] for e in initial}
    taken = {i for edge in second for i in edge}
    rest = ports - taken
    return len(rest) == 1 and all((x in ports) == (y in ports) for x, y in second)


def controls():
    # Four insertion positions in a sorted triple, and a variable
    # pivot on fourteen. The two old orders interchange inputs 6, 7.
    for n, suffix in [
            (4, (((1, 3),), ((0, 1), (2, 3)))),
            (14, (((5, 13),), ((3, 5), (9, 13)),
                  ((1, 3), (5, 6), (7, 9), (11, 13)),
                  tuple((j, j+1) for j in range(0, 14, 2))))]:
        for row in suffix:
            require(all(0 <= a < b < n for a, b in row) and
                    len(set(sum(row, ()))) == 2*len(row), "bad insertion layer")
        pivots = set()
        for flip in range(1 + (n == 14)):
            order = list(range(n-1))
            if flip:
                order[5], order[6] = order[6], order[5]
            pivots.add(order[suffix[0][0][0]]+1)
            for rank in range(n):
                word = [i+(i >= rank) for i in order] + [rank]
                for threshold in range(n+1):
                    bits = [int(i >= threshold) for i in word]
                    require(not errors(apply(suffix, bits)), "insertion failed")
        require(pivots == ({2} if n == 4 else {6, 7}), "pivot ranks")

    # Restrict the 14-wire insertion at either old extreme. These
    # exhibit the two possible old ranks in the 13-wire pivot lemma.
    for fixed, bit, start, rank0 in ((0, 0, 4, 9), (12, 1, 5, 4)):
        reduced = restrict(14, suffix, fixed, bit)
        partner = next(a for a, b in reduced[0] if b == 12)
        seen = set()
        for rev in (False, True):
            order = list(range(12))
            if rev:
                order[start], order[start+1] = order[start+1], order[start]
            seen.add(order[partner]+1)
            probe = 12 if rank0 == 9 else partner
            gate, = [e for e in reduced[1] if probe in e]
            other = next(i for i in gate if i != probe)
            for r in range(13):
                keys = [k+(k >= r) for k in order]+[r]
                for t in range(14):
                    test = [int(k >= t) for k in keys]
                    require(not errors(apply(reduced, test)), "13-key insertion")
                    after = apply(reduced[:1], test)
                    key = rank0-1+int(rank0-1 >= r)
                    require(after[other] == int(key >= t), "wrong old statistic")
        require(seen == {start+1, start+2}, "constant insertion pivot")

    # The maximum width allowing a raw input with four layers left at depth ten.
    from transfer import network as sample
    from suffix import outputs
    q = sample("late12", 12, 10)
    require(sorts(12, q) and all(11 not in sum(row, ()) for row in q[:6]),
            "invalid late input")
    keys = outputs(11, q[:6])
    require(len(keys) == 25 and outputs(12, q[:6]) == keys | {x | 2048 for x in keys},
            "late input product")
    require((5, 11) in q[6] and (3, 5) in q[7] and (7, 11) in q[7],
            "wrong insertion branches")
    require(min(11-x.bit_count() for x in keys if not x >> 5 & 1) == 4 and
            min(x.bit_count() for x in keys if x >> 5 & 1) == 4,
            "pivot range")
    # Bypass the comparison with the free bit in the first insertion layer.
    rest = tuple(edge for edge in q[6] if 11 not in edge)
    for y in outputs(11, q[:6]+(rest,)):
        a, center, b = ((y >> i) & 1 for i in (3, 5, 7))
        require(min(a, center) == (11-y.bit_count() < 4) and
                max(b, center) == (11-y.bit_count() < 8), "insertion pivot identities")


    for n in range(13, 19):
        p = read(n)
        require(len(p) <= 11 and sorts(n, p), "known sorting control")
        require(next(copies(n, (), 0), None) is not None, "missing positive control")
        for k in range(n-(12 if len(p) <= 10 else 14)):
            require(next(copies(n, p[:-4], k), None) is None, "free signal")
        if len(p) == 10:
            for k in range(n-16):
                require(next(copies(n, p[:5], k), None) is None, "copy after five")
    hits = [i for i, key in enumerate(representatives(18)[1], 1)
            if any(single(key, j) for j in (0, 1))]
    require(hits == [290, 292, 298, 318, 324], "single-contact filters")
    print("Late insertion and fixed-input checks passed, filters", *hits, flush=True)


if __name__ == "__main__":
    controls()
