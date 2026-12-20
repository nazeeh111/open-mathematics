"""Two-layer output sets invariant under reflection and complementation."""
from collections import Counter
from functools import lru_cache
from pathlib import Path

from check import parse_rows
from covers import image_after
from filters import representatives
from projections import dual, matchings, require
from reflection import (COUNTS, first_words, mirror_orders, move, ordinary,
                        profiles, raw_census, reduced)
from suffix import outputs

HERE = Path(__file__).resolve().parent


def series(m):
    """Count mirror-symmetric diagrams, their images and all invariant images."""
    dp = profiles(m)
    # Divide out the redundant choices in a diamond and each even uniform cycle.
    for k in [2] + list(range(2, m+1, 2)):
        for i in range(m, k-1, -1):
            for j in range(2, m+1):
                dp[i][j] -= dp[i-k][j-2]
    cnt = [sum(v) for v in dp]
    # Add the choices of half-turns on odd uniform cycles.
    for k in range(3, m+1, 2):
        for i in range(k, m+1):
            cnt[i] += cnt[i-k]
    return dp, cnt


def parts(m, start=3):
    """Multisets of the odd cycle lengths with total at most m."""
    yield ()
    for k in range(start, m+1, 2):
        for tail in parts(m-k, k):
            yield (k,) + tail


def attach(m, sizes, base):
    """Place the ordinary symmetric part inside the exceptional cycles."""
    offset = sum(sizes)
    layers = [[(i+offset, j+offset) for i, j in row] for row in base]
    a = 0
    for k in sizes:
        d = (k-1)//2

        def b(i):
            return 2*m-1-a-((i-d) % k)

        for i in range(k):
            layers[0].append((a+i, b(i)))
            layers[1].append((a+i, b(i-1)))
        a += k
    return tuple(tuple(sorted(row)) for row in layers)


@lru_cache(None)
def central(m):
    if m == 0:
        return (((), ()),)
    if m == 1:
        return ((((0, 1),), ()),)
    if m == 9:
        data = []
        for line in (HERE/"mirror.txt").read_text().splitlines():
            _, a, b = line.split("|")
            data.append(tuple(map(tuple, parse_rows([a, b], 18, 2))))
        return tuple(data)
    raw = raw_census(m)
    indices, _ = reduced(m, raw)
    return tuple(raw[i][2] for i in indices)


def representatives_at(m):
    keys = representatives(2*m)[1]
    for sizes in parts(m):
        for base in central(m-sum(sizes)):
            p = attach(m, sizes, base)
            k = keys.index(ordinary(m, p))+1
            yield sizes, k, p


def check_rows(n, seq):
    for row in seq:
        require(len({x for e in row for x in e}) == 2*len(row)
                and all(0 <= i < j < n for i, j in row), "illegal row")
    require(2*len(seq[0]) == n, "incomplete first row")


def render(cases):
    def line(row):
        return " ".join(f"{i+1},{j+1}" for i, j in row)
    return "".join(f"{'+'.join(map(str, sizes))} {tag} | {line(a)} | {line(b)}\n"
                   for sizes, tag, (a, b) in cases if sizes)


def polarity(n, x):
    return ((1 << n)-1) ^ int(f"{x:0{n}b}"[::-1], 2)


def small(n, cases):
    """Exhaust all ordered pairs of partial matchings, including repeated edges."""
    m = n//2
    data = list(matchings(range(n)))
    permutations = list(mirror_orders(m))

    def mask(X):
        return sum(1 << x for x in X)

    candidates = []
    for _, _, net in cases:
        X = outputs(n, net)
        candidates.append({mask(move(x, p) for x in X) for p in permutations})
    for i, (_, _, net) in enumerate(cases):
        y = mask(outputs(n, net))
        for j, group in enumerate(candidates):
            if i != j:
                require(all(z & y != z for z in group), "redundant class")
    tests = sorted(set.union(*candidates))
    swap = {(i, j): (mask(x for x in range(1 << n) if x >> i & 1 and not x >> j & 1),
                     (1 << j)-(1 << i)) for i in range(n) for j in range(i+1, n)}
    ops = [tuple(swap[e] for e in row) for row in data]
    duals = [(1 << x, 1 << polarity(n, x))
             for x in range(1 << n) if x < polarity(n, x)]
    symmetric = set()
    count = 0
    for first in data:
        base = mask(outputs(n, (first,)))
        for second, changes in zip(data, ops):
            y = base
            for site, distance in changes:
                bad = y & site
                y = (y ^ bad) | (bad << distance)
            if n <= 6:
                require(y == mask(outputs(n, (first, second))), "word-set control")
            if any(bool(y & a) != bool(y & b) for a, b in duals):
                continue
            count += 1
            symmetric.add(y)
    for y in symmetric:
        require(any(z & y == z for z in tests), "missing invariant image")
    print("Invariant two-layer controls", n, len(data)**2, count, len(symmetric),
          flush=True)
    return len(data)**2, count, len(symmetric)


def audit():
    require(series(0) == ([[1]], [1]), "wrong empty series")
    dp, counts = series(9)
    for m in range(1, 9):
        d, c = series(m)
        require(c == counts[:m+1] and d == [r[:m+1] for r in dp[:m+1]],
                "inconsistent truncated series")
    require(dp[9] == [0, 167, 0, 79, 0, 3, 0, 0, 0, 0], "wrong profile")
    require(counts[9] == 311, "wrong series coefficient")
    for n, row in COUNTS.items():
        require(sum(dp[n//2]) == row[-1], "image coefficient")
    print("All coefficients", counts, flush=True)
    for n in (4, 6, 8, 18):
        m = n//2
        data = list(representatives_at(m))
        require(len(data) == counts[m], "wrong number of cases")
        anti = [polarity(n, x) for x in range(1 << n)]
        for sizes, k, p in data:
            check_rows(n, p)
            for layer in p:
                require(bool(sizes) == ((layer,) != dual((layer,), n)),
                        "wrong type of symmetry")
            X = image_after(first_words(p[0]), p[1])
            require(all(anti[x] in X for x in X), "broken output symmetry")
        # Independently group the sets using all the inequalities and actual images.
        selected, _ = reduced(m, [(0, k, p) for sizes, k, p in data])
        require(len(selected) == len(data), "equivalent invariant outputs")
        if n <= 8:
            expected = {4: (100, 52, 11), 6: (5776, 696, 89), 8: (583696, 12928, 981)}
            require(small(n, data) == expected[n], "wrong small census")
        if n == 18:
            require(render(data) == (HERE/"turns.txt").read_text(), "wrong examples")
            print("Extra components", Counter(s for s, k, p in data if s), flush=True)


if __name__ == "__main__":
    audit()
