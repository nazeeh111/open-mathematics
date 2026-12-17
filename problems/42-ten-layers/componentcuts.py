"""Test disconnected prefixes by small restricted images and a common suffix.

Each case has its own LRAT proof. The small lists used for
these formulas are rebuilt by shortprefix.cpp in the families stage.
"""
from functools import lru_cache
from itertools import combinations, permutations
from pathlib import Path
import subprocess
import tempfile

from components import shape
from covers import image_after
from projections import matchings, require
from suffix import Formula, chain, relabel, window

ROOT = Path(__file__).resolve().parent
SPLIT18 = ("FourA", "FourB", "FourC", "FourD", "FivePivot", "SixSlice")
EIGHT = ("EightNineA", "EightNineB", "EightNineC")
SEVEN = ("SevenTenA", "SevenTenB")
TWO = "TwoFifteen"
SIX = "SixEleven"
FIVE = "FiveTwelve"
SPARSE = {4: "FourThirteen", 3: "ThreeFourteen"}
CASES = SPLIT18 + EIGHT + SEVEN + (SIX, TWO, FIVE) + tuple(SPARSE.values())


@lru_cache(None)
def records(m, depth=5, sparse=False):
    label = "7-5" if (m, depth) == (7, 5) else str(m)
    if sparse:
        require((m, depth) == (9, 5), "no sparse list at this width or depth")
        label = "9-sparse"
    path = ROOT / f"proofs/cover{label}.txt"
    values = []
    for line in path.read_text(encoding="ascii").splitlines():
        row = list(map(int, line.split()))
        require(row == sorted(set(row)) and row[0] == 0 and row[-1] == (1 << m)-1,
                "invalid list of words")
        require(shape(m, "") <= set(row), "missing chain")
        values.append(frozenset(row))
    sizes = {(7, 3): 52, (7, 5): 2, (8, 5): 3, (9, 5): 201}
    require(len(set(values)) == len(values) == (5739 if sparse else sizes[m, depth]), "invalid cover")
    return tuple(values)


def reflected(words, n):
    return {sum((1-((x >> i) & 1)) << (n-1-i) for i in range(n)) for x in words}


def expand(words, n, width, low, dual):
    require(0 <= low <= width-n, "bad number of low constants")
    top = (1 << width)-(1 << (low+n))
    source = reflected(words, n) if dual else words
    return {top | (x << low) for x in source} | shape(width, "")


def alternatives(name):
    if name in SPARSE.values():
        a = next(k for k, tag in SPARSE.items() if tag == name)
        tables = [expand(words, 9, 17-a, 2, dual) for dual in (0, 1)
                  for words in records(9, sparse=True)]
        require(len(tables) == len(set(map(frozenset, tables))) == 11478,
                "wrong sparse test count")
        return 17, a, shape(a, ""), tables
    if name in (SIX, FIVE, TWO):
        a = {SIX: 6, FIVE: 5, TWO: 2}[name]
        tables = [expand(words, 9, 17-a, 1, dual) for dual in (0, 1)
                  for words in records(9)]
        return 17, a, shape(a, ""), tables
    if name in EIGHT + SEVEN:
        a, group = (8, EIGHT) if name in EIGHT else (7, SEVEN)
        left = records(a)[group.index(name)]
        tables = [expand(words, 9, 17-a, 0, dual) for dual in (0, 1)
                  for words in records(9)]
        require(len(tables) == 402, "bad nine-wire count")
        return 17, a, left, tables
    require(name in SPLIT18, "unknown split")
    if name in ("FivePivot", "SixSlice"):
        a, low = (5, 4) if name == "FivePivot" else (6, 1)
        tables = [expand(words, 9, 18-a, low, dual) for dual in (0, 1)
                  for words in records(9)]
        require(len(tables) == 402, "bad nine-wire count")
    else:
        a, low = 4, CASES.index(name)
        tables = [expand(words, 7, 14, low, dual) for words in records(7, 3)
                  for dual in (0, 1)]
        require(len(tables) == 104, "bad seven-wire count")
    return 18, a, shape(a, ""), tables


def forced_block(f, shift, size):
    """Two adjacent final pairs, with one or two crossings a layer earlier."""
    for rank in ((1, 5, 9) if size == 8 else (4, 6)):
        i = shift+rank-1
        for j in (i, i+2):
            f.add(f.edge(4, j, j+1))
        cross = [f.edge(3, u, v) for u in (i, i+1) for v in (i+2, i+3)]
        f.add(*cross)
        if rank == 5 and size == 8:
            for gate in cross:
                f.add(*(other for other in cross if other != gate))


def reachable(f, n):
    """Reachability from a wire after t suffix layers to a specified output."""
    path = {(5, i, k): 1 if i == k else -1 for i in range(n) for k in range(n)}
    for t in range(4, 0, -1):
        for i in range(n):
            for k in range(n):
                z = f.var()
                path[t, i, k] = z
                same = path[t+1, i, k]
                f.add(-same, z)
                for j in range(n):
                    gate = f.edge(t, i, j)
                    if gate < 0:
                        continue
                    other = path[t+1, j, k]
                    f.add(-gate, -other, z)
                    f.add(-gate, -z, same, other)
                f.add(-z, same, *f.incident[t, i])
    return path


def two(f, order):
    """The two forced late insertions from a two-wire component."""
    n = len(order)
    require(n == 17 and order.index(0) < order.index(1), "wrong two-wire labels")
    f.add(f.edge(0, order.index(0), order.index(13)))  # X meets old rank 12
    f.add(*(f.edge(0, order.index(1), order.index(1+r)) for r in range(4, 12)))
    forced_block(f, 0, 8)
    forced_block(f, 5, 7)
    path = reachable(f, n)

    def ask(conditions, t, i, lo, hi):
        for k in range(lo-1, hi):
            f.add(*(-x for x in conditions), path[t, i, k])

    first = (((1, 8), (5, 12)), ((6, 12), (11, 17)))
    second = (((1, 4), (5, 8), (5, 8), (9, 12)),
              ((6, 8), (9, 12), (11, 14), (15, 17)))
    for side in (0, 1):
        i = order.index(side)
        for j in range(n):
            if order[j] < 2:
                continue
            start = min(i, j) if side == 0 else max(i, j)
            g = f.edge(0, i, j)
            f.add(-g, *f.incident[1, start])
            for u in range(n):
                e = f.edge(1, start, u)
                if e < 0:
                    continue
                for r, c in enumerate(sorted((start, u))):
                    ask((g, e), 2, c, *first[side][r])
                    f.add(-g, -e, *f.incident[2, c])
                    for v in range(n):
                        h = f.edge(2, c, v)
                        if h < 0:
                            continue
                        for s, z in enumerate(sorted((c, v))):
                            ask((g, e, h), 3, z, *second[side][2*r+s])


def partner_costs(f, order, tables, choose):
    """Necessary rank intervals for the contacts in a 5+12 partition."""
    n = len(order)
    a, b = 5, 12
    require(n == a+b and [x for x in order if x < a] == list(range(a)),
            "wrong short chain")
    path = reachable(f, n)

    def labels():
        ids = {k: f.var() for k in range(1, b+1)}
        f.add(*ids.values())
        for x, y in combinations(ids.values(), 2):
            f.add(-x, -y)
        return ids

    # A word with j zeroes (ones) gives a forcing set of at most j
    # zeroes (ones) for any position having the indicated value.
    witnesses = {}
    for flag, words in zip(choose, tables, strict=True):
        for j in range(b):
            for bit in (0, 1):
                cost = min(x.bit_count() if bit else b-x.bit_count()
                           for x in words if ((x >> j) & 1) == bit)
                witnesses.setdefault((j, bit, cost), []).append(flag)
    smaller = {}
    for j in range(b):
        for bit in (0, 1):
            for s in range(1, b+1):
                group = [flag for k in range(1, s) for flag in witnesses.get((j, bit, k), ())]
                if group:
                    v = f.var()
                    smaller[j, bit, s] = v
                    for flag in group:
                        f.add(-flag, v)

    def need(conditions, t, i, start, end):
        for k in range(start, end+1):
            f.add(*(-x for x in conditions), path[t, i, k])

    forced = {}
    for shift in range(6):
        for size in (7, 8):
            v = f.var()
            forced[shift, size] = v
            start = len(f.clauses)
            forced_block(f, shift, size)
            for k in range(start, len(f.clauses)):
                f.clauses[k] = (-v, *f.clauses[k])
        f.add(-forced[shift, 7], -forced[shift, 8])

    for r in range(a):
        i = order.index(r)
        low, high = labels(), labels()
        for u, x in low.items():
            for v, y in high.items():
                if u+v > b+1 or (u-1).bit_length()+(v-1).bit_length() > 5:
                    f.add(-x, -y)
        f.add(*(f.edge(0, i, order.index(a+j)) for j in range(b)))
        for j in range(b):
            z = order.index(a+j)
            g = f.edge(0, i, z)
            for bit, ids in enumerate((low, high)):
                for s, label in ids.items():
                    if (j, bit, s) in smaller:
                        f.add(-label, -g, -smaller[j, bit, s])
            lo, hi = sorted((i, z))
            # r and the destination numbers are zero-based.
            for u, x in low.items():
                need((g, x), 1, lo, min(r, u-1), r)
                need((g, x), 1, hi, r+u, r+b)
            for v, y in high.items():
                need((g, y), 1, lo, r, r+b-v)
                need((g, y), 1, hi, r+b, max(r+b, n-v))
            # One additional pin on the old side leaves twelve live.
            for cost, place, shift in ((high[1], lo, r), (low[1], hi, r+1)):
                f.add(-cost, forced[shift, 7], forced[shift, 8])
                f.add(-cost, -g, *f.incident[1, place])
                for mate in range(n):
                    e = f.edge(1, place, mate)
                    if e < 0:
                        continue
                    for size in (7, 8):
                        conditions = (cost, g, e, forced[shift, size])
                        first, second = sorted((place, mate))
                        need(conditions, 2, first, shift, shift+size-1)
                        need(conditions, 2, second, shift+12-size, shift+11)


def instance(name):
    n, a, left, tables = alternatives(name)
    base = shape(n-a, "")
    grid = {x | (y << a) for y in base for x in left}
    order = chain(grid, n)
    tests = relabel(grid, order)
    require([x for x in order if x >= a] == list(range(a, n)), "broken chain")
    if n == 18:
        require([x for x in order if x < a] == list(range(a)), "broken short chain")
    f = Formula(n, 5)

    # On eighteen wires every short-list position must meet a distinct old key.
    # With a = 5 the extreme old positions cannot be partners. The median
    # of the short list has a partner in the first four old positions.
    pivot = name == "FivePivot"
    for i, c in enumerate(order):
        if n == 18 and c < a:
            f.add(*(f.edge(0, i, j) for j, v in enumerate(order)
                    if v >= a and (not pivot or a < v < n-1)))
    if pivot:
        f.add(*(f.edge(0, i, j) for i, c in enumerate(order) if c == 2
                for j, v in enumerate(order) if a <= v < a+4))

    choose = [f.var() for _ in tables]
    f.add(*choose)

    def place(x):
        return sum(((x >> r) & 1) << i for i, r in enumerate(order))

    def key(x):
        l, r = window(x, n)
        return r-l, x

    for x in sorted(tests, key=key):
        f.add_word(x)
    extra = set.union(*tables)-base
    for y in sorted(extra, key=lambda z: key(place(z << a))):
        active = f.var()
        for j, words in enumerate(tables):
            if y in words:
                f.add(-choose[j], active)
        for x in sorted(left):
            first = len(f.clauses)
            f.add_word(place(x | (y << a)))
            for j in range(first, len(f.clauses)):
                f.clauses[j] = (-active, *f.clauses[j])
    if name == TWO:
        two(f, order)
    if name == FIVE:
        partner_costs(f, order, tables, choose)
    if name in SPARSE.values():
        # Leaving a free key at time six would require at least five pins.
        require([x for x in order if x < a] == list(range(a)), "broken short chain")
        cost = 6-a
        for i in range(a):
            f.add(*(f.edge(0, order.index(i), order.index(a+j-1))
                    for j in range(cost, n-a-cost+2)))
    return f, order, len(left)*(len(base)+len(extra))


def rebuild(binary, n, depth, limit=None):
    k = n//2 if limit is None else limit
    out = subprocess.check_output([str(binary), str(n), str(depth), str(k), str(k)],
                                  text=True)
    stages, images = [], []
    for line in out.splitlines():
        label, *row = line.split()
        if label == "layer":
            stages.append(tuple(map(int, row)))
        else:
            require(label == "set", "unexpected prefix output")
            images.append(frozenset(map(int, row)))
    require([s[0] for s in stages] == list(range(2, depth+1)), "missing layer")
    require(images and len(images) == stages[-1][-1], "missing images")
    print(f"Width {n}, depth {depth}, first two limits {k}, generated, distinct, retained per layer",
          stages, flush=True)
    return tuple(images)


def brute(binary, n, limit=None):
    # Every first matching, every second matching and every third matching.
    # Compare full word sets under all permutations and both polarities.
    levels = {frozenset(range(1 << n))}
    all_rows = list(matchings(range(n)))
    for length in range(1, 4):
        rows = (all_rows if limit is None or length > 2
                else [row for row in all_rows if len(row) <= limit])
        levels = {frozenset(image_after(set(s), row)) for s in levels for row in rows}
        if length < 2:
            continue
        reduced = rebuild(binary, n, length, limit)
        require(set(reduced) <= levels, "unrealized control set")
        possible = set()
        for perm in permutations(range(n)):
            table = [sum(((x >> i) & 1) << j for i, j in enumerate(perm))
                     for x in range(1 << n)]
            for words in reduced:
                for flip in (0, (1 << n)-1):
                    possible.add(frozenset(table[x] ^ flip for x in words))
        require(all(any(z <= x for z in possible) for x in levels), "bad cover on control")


def audit():
    build = ROOT / ".build"
    build.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=build, prefix="prefix-", delete=False) as temp:
        binary = Path(temp.name)
    try:
        subprocess.run(["c++", "-std=c++17", "-O3", str(ROOT / "shortprefix.cpp"),
                        "-o", str(binary)], check=True)
        for n in (4, 5):
            brute(binary, n)
            brute(binary, n, 1)
        for n, d in ((4, 3), (5, 5), (6, 5), (8, 6)):
            require(rebuild(binary, n, d) == (frozenset(shape(n, "")),),
                    "failed known sorting depth")
        for n, d in ((7, 3), (7, 5), (8, 5), (9, 5)):
            require(rebuild(binary, n, d) == records(n, d), "stored prefix list changed")
        require(rebuild(binary, 9, 5, 2) == records(9, sparse=True), "wrong sparse cover")
    finally:
        binary.unlink(missing_ok=True)
    print("Small-prefix cover and controls passed.", flush=True)


if __name__ == "__main__":
    audit()
