"""Suffix tests after fixing constants at an intermediate cut.

Here a set bit is a one. Complementation interchanges the two levels
of the consecutive-level test in the paper, without changing connectivity.
"""
from itertools import product

from controls import check_assignment, normalize, run
from projections import matchings, read, require
from suffix import chain, outputs, relabel


def section(Y, n, zeros, ones):
    """Delete the specified positions, in increasing order of surviving wires."""
    full = (1 << n) - 1
    require(0 <= zeros <= full and 0 <= ones <= full and not zeros & ones,
            "overlapping or out-of-range pins")
    fixed = zeros | ones
    free = [i for i in range(n) if not fixed >> i & 1]
    return {sum(((x >> i) & 1) << k for k, i in enumerate(free))
            for x in Y if x & fixed == ones}


def connected(X, n):
    levels = [set() for _ in range(n+1)]
    full = (1 << n) - 1
    for x in X:
        require(0 <= x <= full, "nonbinary word")
        levels[x.bit_count()].add(x)
    if not all(levels):
        return False
    for lo, hi in zip(levels, levels[1:]):
        pending = [next(iter(hi))]
        seen = set(pending)
        while pending:
            x = pending.pop()
            lower = x in hi
            other = lo if lower else hi
            bits = x if lower else full ^ x
            while bits:
                bit = bits & -bits
                bits -= bit
                y = x ^ bit
                if y in other and y not in seen:
                    seen.add(y)
                    pending.append(y)
        if len(seen) != len(lo)+len(hi):
            return False
    return True


def bypass(n, zeros, ones, order, suffix):
    """Transport each surviving position, untangling along the way."""
    m = len(order)
    labels = iter(order.index(i) for i in range(m))
    position = [-1 if zeros >> i & 1 else m if ones >> i & 1 else next(labels)
                for i in range(n)]
    result = []
    for row in suffix:
        gates = []
        for i, j in row:
            a, b = sorted((position[i], position[j]))
            if 0 <= a and b < m:
                gates.append((a, b))
            position[i], position[j] = a, b
        result.append(tuple(sorted(gates)))
    require([i for i in position if 0 <= i < m] == list(range(m)), "changed wire order")
    return result


def submasks(a):
    b = a
    while True:
        yield b
        if not b:
            return
        b = (b-1) & a


def marked(Y, n):
    full = (1 << n) - 1
    lows = sum(1 << i for i in range(n) if full ^ (1 << i) in Y)
    highs = sum(1 << i for i in range(n) if 1 << i in Y)
    for zeros in submasks(lows):
        for ones in submasks(highs & ~zeros):
            yield zeros, ones


def controls():
    # With a perfect first matching every choice of singleton markers
    # admits distinct sources. Test all at width four, with idles later.
    rows = tuple(matchings(range(4)))
    count = positives = 0
    for first in rows:
        if len(first) != 2:
            continue
        for a, b in product(rows, repeat=2):
            Y = outputs(4, (first, a, b))
            for zeros, ones in marked(Y, 4):
                X = section(Y, 4, zeros, ones)
                m = 4 - (zeros | ones).bit_count()
                require(connected(X, m), "disconnected extreme restriction")
                count += 1

    # Arbitrary cuts of actual sorters. The direct test can apply even
    # when a particular choice of singleton markers is unavailable.
    for n in (4, 6, 8, 10):
        net = read(n)
        for k in range(1, len(net)-1):
            Y = outputs(n, net[:k])
            poles = sorted(marked(Y, n), key=lambda x: (sum(x).bit_count(), x))
            choices = sorted({poles[0], poles[-1], poles[len(poles)//2], (1, 1 << (n-1))})
            if n == 6 and k == 1:
                # The first pair is (1,6). Force both its outputs to zero.
                # Position 6 cannot be the only zero after that comparison.
                require((33, 0) not in poles and connected(section(Y, n, 33, 0), 4),
                        "expected a connected slice without singleton witnesses")
                choices.append((33, 0))
            for zeros, ones in choices:
                m = n - (zeros | ones).bit_count()
                X = section(Y, n, zeros, ones)
                if m < 2 or not connected(X, m):
                    continue
                order = chain(X, m)
                states = relabel(X, order)
                tail = bypass(n, zeros, ones, order, net[k:])
                check_assignment(m, states, normalize(m, states, tail))
                positives += 1
    require((count, positives) == (3324, 45), "changed restriction controls")

    # A one-bit cut larger than the projection from the sole source.
    q = tuple(tuple((i+1, j+1) for i, j in r) for r in read(3)) + (((0, 2),),)
    Y = outputs(4, q)
    T = section(Y, 4, 1, 0)
    require(2 in T and len(T) == 5 and connected(T, 3), "cut example")
    for x in range(0, 16, 2):
        for row in q:
            x = run(row, x)
        require(x != 4, "word accessible from the pinned input")

    # Endpoints alone do not guarantee connectivity.
    q = (((0, 1),),) + tuple(tuple((i+2, j+2) for i, j in r) for r in read(4))
    Y = outputs(6, q + (((0, 2), (1, 5)),))
    require(section(Y, 6, 3, 36) == {0, 3}, "gap in the two-bit interval")
    require(not connected({0, 3}, 2), "missing intermediate level")
    chain4 = {0, 8, 12, 14, 15}
    bad = chain4 | {9}
    require(not connected(bad, 4) and {run(((0, 2),), x) for x in bad} == chain4,
            "long-edge control")
    print(f"Cut restrictions: {count} marked checks, {positives} verified suffix models.",
          flush=True)


if __name__ == "__main__":
    controls()
