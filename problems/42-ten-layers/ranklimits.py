"""Forcing costs, possible rank intervals, and restrictions of tight signals."""
from functools import lru_cache
from itertools import combinations, combinations_with_replacement

from projections import apply, masks, read, require
from transfer import network

# Entries for wires 1,...,9. Reflect at the middle.
WIDTHS = {5: (1, 2, 3, 4, 5, 6, 6, 7, 8),
          6: (1, 1, 2, 3, 4, 5, 5, 5, 6),
          7: (1, 1, 1, 1, 2, 3, 3, 3, 3),
          8: (1, 1, 1, 1, 1, 2, 2, 2, 2)}


@lru_cache(None)
def levels(n):
    """One word set per Hamming weight."""
    result = [(1 << (1 << n))-1] + [0]*n
    for i, x in enumerate(masks(n)):
        for j in range(i, -1, -1):
            result[j+1] |= result[j] & x
            result[j] &= ~x
    return result


def costs(n, f):
    steps = levels(n)
    a = next(i for i in range(n+1) if ~f & steps[n-i])
    b = next(i for i in range(n+1) if f & steps[i])
    return a, b


def certificate_union(n, f, size):
    """Which inputs occur in a zero certificate of this cardinality?"""
    used = set()
    full = (1 << n)-1
    for subset in combinations(range(n), size):
        high = full-sum(1 << i for i in subset)
        if not (f >> high & 1):
            used.update(subset)
    return used


def algebra(n, h, a, b):
    i, j = (a-1).bit_length(), (b-1).bit_length()
    if i+j > h or (a*b == (1 << h) and a*b > n):
        return False
    for x, y, k in ((a, b, i), (b, a, j)):
        if x >= 2 and 4*y > n+(1 << (h+1-k)):
            return False
        if x >= 4 and 64*y > 8*(1 << h)+13*n:
            return False
        if h == 6 and n <= 18 and x >= 8 and y >= 7:
            return False
    return True


def small():
    """All functions obtainable by binary minima and maxima at bounded depth."""
    for n, depth in ((3, 4), (4, 4), (5, 4), (6, 3)):
        functions = set(masks(n))
        for h in range(1, depth+1):
            after = set(functions)
            for f, g in combinations_with_replacement(functions, 2):
                after.update((f & g, f | g))
            functions = after
            for f in functions:
                a, b = costs(n, f)
                require(algebra(n, h, a, b), "small certificate bound")
                if a >= 2:
                    u = certificate_union(n, f, 2)
                    require(4*b <= (1 << h)+len(u), "pair support")
                if a >= 4:
                    u = certificate_union(n, f, 4)
                    require(64*b <= 8*(1 << h)+13*len(u), "four-set support")
        print("Monotone functions", n, depth, len(functions), flush=True)


def position(n, h, i):
    """The printed table uses selection theorems specific to this width."""
    require(n == 18 and h in WIDTHS and 1 <= i <= n, "outside the rank table")
    candidates = []
    for a in range(1, i+1):
        for b in range(1, n+2-i):
            if not algebra(n, h, a, b):
                continue
            width = n+2-a-b
            if h == 7 and width <= 2 and a >= 5 and b >= 5:
                continue
            if h == 8 and width == 1 and a >= 6 and b >= 6:
                continue
            candidates.append(width)
    return min(candidates)


def check_network(n, q):
    state = masks(n)
    for h, layer in enumerate(q, 1):
        state = apply([layer], state)
        for i, f in enumerate(state, 1):
            a, b = costs(n, f)
            require(a <= i <= n+1-b and algebra(n, h, a, b), "witness costs")
            if n != 18 or h not in WIDTHS:
                continue
            size = n+2-a-b
            require(WIDTHS[h][min(i-1, n-i)] <= size, "narrow witness interval")
            if critical(h, a, size):
                require(full_support(~f & levels(n)[n-a], f & levels(n)[b]),
                        "missing input choice")


def critical(h, a, size):
    return (h == 7 and size == 3 and 7 <= a <= 10 or
            h == 8 and size == 2 and 7 <= a <= 11)


def full_support(zeros, ones):
    return all(words & x and words & ~x for words in (zeros, ones) for x in masks(18))


def support_controls():
    """Synthetic monotone functions for testing the mask predicate only."""
    n = 18
    x, y, z = masks(n)[:3]
    tie = (x & y) | (x & z) | (y & z)
    cases = rejected = 0
    for h, width in ((7, 3), (8, 2)):
        for a in range(7, 13):
            if not critical(h, a, width):
                continue
            b = 20-width-a
            # On the unspecified levels take a majority of three input bits.
            f = sum(levels(n)[n-a+1:]) | (tie & sum(levels(n)[b:n-a+1]))
            require(costs(n, f) == (a, b), "synthetic band")
            lo = ~f & levels(n)[n-a]
            hi = f & levels(n)[b]
            require(full_support(lo, hi), "synthetic full support")
            cases += 1
            for pair in ((lo & x, hi), (lo & ~x, hi), (lo, hi & x), (lo, hi & ~x)):
                require(not full_support(*pair), "accepted deficient mask")
                rejected += 1
    require((cases, rejected) == (9, 36), "critical controls")


def audit():
    support_controls()
    small()
    for n, h, i in ((9, 7, 5), (11, 8, 6)):
        require(costs(n, apply(read(n), masks(n))[i-1]) == (i, n+1-i),
                "missing smaller-width control")
        try:
            position(n, h, i)
        except ValueError:
            pass
        else:
            raise ValueError("table used at smaller width")
    for h, half in WIDTHS.items():
        observed = tuple(position(18, h, i) for i in range(1, 19))
        require(observed == half+half[::-1], "wrong rank profile")
    for n in range(3, 19):
        check_network(n, read(n))
    for name in ("fortynine18", "twins18", "compact18", "Pair521", "extension"):
        check_network(18, network(name, 18, 11))
    print("Rank intervals on widths 3 through 18 and the central width table passed.",
          flush=True)


if __name__ == "__main__":
    audit()
