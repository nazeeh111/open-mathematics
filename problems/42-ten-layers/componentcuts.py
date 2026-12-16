"""Test disconnected prefixes by small restricted images and a common suffix.

Each case has its own LRAT proof. The seven- and nine-wire lists used for
these formulas are rebuilt by shortprefix.cpp in the families stage.
"""
from functools import lru_cache
from itertools import permutations
from pathlib import Path
import subprocess
import tempfile

from components import shape
from covers import image_after
from projections import matchings, require
from suffix import Formula, chain, relabel, window

ROOT = Path(__file__).resolve().parent
CASES = ("FourA", "FourB", "FourC", "FourD", "FivePivot", "SixSlice")


@lru_cache(None)
def records(m):
    path = ROOT / f"proofs/cover{m}.txt"
    values = []
    for line in path.read_text(encoding="ascii").splitlines():
        row = list(map(int, line.split()))
        require(row == sorted(set(row)) and row[0] == 0 and row[-1] == (1 << m)-1,
                "invalid list of words")
        require(shape(m, "") <= set(row), "missing chain")
        values.append(frozenset(row))
    require(len(set(values)) == len(values) == {7: 52, 9: 201}[m], "invalid cover")
    return tuple(values)


def reflected(words, n):
    return {sum((1-((x >> i) & 1)) << (n-1-i) for i in range(n)) for x in words}


def expand(words, n, width, low, dual):
    require(0 <= low <= width-n, "bad number of low constants")
    top = (1 << width)-(1 << (low+n))
    source = reflected(words, n) if dual else words
    return {top | (x << low) for x in source} | shape(width, "")


def alternatives(name):
    require(name in CASES, "unknown split")
    if name in ("FivePivot", "SixSlice"):
        a, low = (5, 4) if name == "FivePivot" else (6, 1)
        tables = [expand(words, 9, 18-a, low, dual) for dual in (0, 1)
                  for words in records(9)]
        require(len(tables) == 402, "bad nine-wire count")
    else:
        a, low = 4, CASES.index(name)
        tables = [expand(words, 7, 14, low, dual) for words in records(7)
                  for dual in (0, 1)]
        require(len(tables) == 104, "bad seven-wire count")
    return a, tables


def instance(name):
    a, tables = alternatives(name)
    n = 18
    left, base = shape(a, ""), shape(n-a, "")
    grid = {x | (y << a) for y in base for x in left}
    order = chain(grid, n)
    tests = relabel(grid, order)
    require([x for x in order if x < a] == list(range(a)) and
            [x for x in order if x >= a] == list(range(a, n)), "not an interleaving")
    f = Formula(n, 5)

    # Every position in the short sorted list must meet a distinct old key.
    # With a = 5 the extreme old positions cannot be partners. The median
    # of the short list has a partner in the first four old positions.
    pivot = name == "FivePivot"
    for i, c in enumerate(order):
        if c < a:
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
    return f, order, len(left)*(len(base)+len(extra))


def rebuild(binary, n, depth):
    out = subprocess.check_output([str(binary), str(n), str(depth), str(n//2),
                                   str(n//2)], text=True)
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
    print(f"Width {n}, depth {depth}, generated, distinct, retained per layer",
          stages, flush=True)
    return tuple(images)


def brute(binary, n):
    # Every first matching, every second matching and every third matching.
    # Compare full word sets under all permutations and both polarities.
    levels = {frozenset(range(1 << n))}
    all_rows = list(matchings(range(n)))
    for length in range(1, 4):
        levels = {frozenset(image_after(set(s), row)) for s in levels for row in all_rows}
        if length < 2:
            continue
        reduced = rebuild(binary, n, length)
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
        for n, d in ((4, 3), (5, 5), (6, 5), (8, 6)):
            require(rebuild(binary, n, d) == (frozenset(shape(n, "")),),
                    "failed known sorting depth")
        for n, d in ((7, 3), (9, 5)):
            require(rebuild(binary, n, d) == records(n), "stored prefix list changed")
    finally:
        binary.unlink(missing_ok=True)
    print("Small-prefix cover and controls passed.", flush=True)


if __name__ == "__main__":
    audit()
