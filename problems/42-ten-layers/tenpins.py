"""Universal nine-wire tests inside four-layer images on ten wires."""
from itertools import permutations
from pathlib import Path
import subprocess

from collections import Counter
from balanced import EIGHT, combine, reverse, transform
from covers import image_after
from check import parse_rows
from componentcuts import brute, rebuild
from components import shape
from halves import template
from minfour import build_at, count_rows
from projections import matchings, require
from suffix import outputs

ROOT = Path(__file__).resolve().parent
UNIVERSAL = {0, 64, 256, 320, 336, 340, 384, 448, 464, 468, 470,
             480, 496, 500, 502, 504, 508, 510, 511}
DIRECT = {0, 512, 544, 768, 800, 832, 864, 872, 896, 928, 960, 992,
          1000, 1004, 1008, 1016, 1020, 1022, 1023}
PAIR = (13151, 15774)
FIVE = (14303, 16318, 29567, 30559, 30679)


def wrap(n, family):
    """Include either constant on the extra wire, in each polarity."""
    result = []
    for words in family:
        require(shape(n, "") <= words, "incomplete sorted chain")
        for X in (words, reverse(n, words)):
            result.append({x << 1 for x in X} | {(2 << n)-1})
            result.append({x | (1 << n) for x in X} | {0})
    return result


def sweep(prefix, search, n, families):
    parents = rebuild(prefix, n, 3)

    def emit(items):
        yield len(items)
        for X in items:
            yield len(X)
            yield from sorted(X)

    data = [n, len(families)]
    for group in families:
        data.extend(emit(group))
    data.extend(emit(parents))
    ans = subprocess.check_output([str(search)], text=True,
                                  input=" ".join(map(str, data))+"\n")
    header, *results = [list(map(int, s.split())) for s in ans.splitlines()]
    total = sum(1 for _ in matchings(range(n)))
    trials = sum(count_rows(n, X) for X in parents)
    require(header == [len(parents), total, trials, total*len(parents)-trials],
            "wrong number of fourth matchings")
    for group, hits in zip(families, results, strict=True):
        require(len(group) == len(hits) and min(hits) >= 0 and sum(hits) == trials,
                "incomplete fourth-layer check")
    print(f"Width {n}, {len(parents)} parents, {trials} active rows.", flush=True)
    return len(parents), trials, results


def slices(n, X):
    """Delete one fixed coordinate. Skip slices missing a constant word."""
    full = (1 << (n-1))-1
    result = set()
    for i in range(n):
        for bit in (0, 1):
            Y = frozenset((x & ((1 << i)-1)) | ((x >> (i+1)) << i)
                          for x in X if (x >> i) & 1 == bit)
            if 0 in Y and full in Y:
                result.add(Y)
    return result


def encode(X):
    return sum(1 << x for x in X)


def orientations(m, X):
    """Return every relabeling of X containing the sorted chain."""
    full = (1 << m)-1
    dest = [0]*m
    found = set()

    def descend(y, k):
        if y == 0:
            found.add(encode(transform(X, 0, dest)))
            return
        for i in range(m):
            if y & (1 << i) and (y ^ (1 << i)) in X:
                dest[i] = k
                descend(y ^ (1 << i), k+1)

    descend(full, 0)
    return found


def alternatives(n, X):
    m = n-1
    out = set()
    for Y in slices(n, X):
        for Z in (Y, reverse(m, Y)):
            out.update(orientations(m, Z))
    return out


def maximal(sets, target):
    """Keep all maximal sets. Here every input contains the same chain."""
    if not sets:
        return []
    common = next(iter(sets))
    for x in sets:
        common &= x
    hits = {}
    result = []
    for x in sorted(sets, key=int.bit_count, reverse=True):
        if x.bit_count() < target:
            break
        # hits[b] indexes previously inserted sets containing b. A nonempty
        # intersection of these indices exhibits a containing set.
        candidates = (1 << len(result))-1
        z = x ^ common
        while z and candidates:
            candidates &= hits.get(z & -z, 0)
            z &= z-1
        if candidates:
            continue
        index = 1 << len(result)
        result.append(x)
        z = x ^ common
        while z:
            bit = z & -z
            hits[bit] = hits.get(bit, 0) | index
            z ^= bit
    return result


def intersect(states, choices, target):
    return maximal({a & b for a in states for b in choices}, target)


def small(prefix, search):
    for n in (4, 5):
        brute(prefix, n)
        m = n-1
        for layer in matchings(range(n)):
            X = outputs(n, [layer])
            direct = set()
            for order in permutations(range(n)):
                for sign in (0, 1):
                    Y = transform(X, sign, order)
                    for bit in (0, 1):
                        Z = {x >> 1 for x in Y if x & 1 == bit}
                        if shape(m, "") <= Z:
                            direct.add(encode(Z))
            require(alternatives(n, X) == direct, "control slice mismatch")
            if layer:
                family = maximal(direct, n)
                expected = {x for x in direct if not any(x != y and x & y == x
                                                        for y in direct)}
                require(set(family) == expected, "control maximal family")
            if not layer:
                require(direct == {(1 << (1 << m))-1}, "idle control")
            else:
                chain = encode(shape(m, ""))
                require(intersect([chain], direct, n) == [chain], "intersection")
                require(not intersect([chain], direct, n+1), "threshold")
    for n in range(3, 7):
        tests = [{x for x in range(1 << n) if not x >> i & 1 or x >> j & 1}
                 for i in range(n) for j in range(i+1, n)]
        tests.append(shape(n, ""))
        sweep(prefix, search, n, [tests])  # C++ compares every answer with brute force
    sweep(prefix, search, 9, [wrap(8, [EIGHT])])


def labels(m, X):
    return orientations(m, X) | orientations(m, reverse(m, X))


def obstruction():
    rows = (ROOT/"networks/pin-obstruction.txt").read_text().splitlines()
    require(len(rows) == 22, "missing obstruction")
    states = {9: None, 10: None}
    for j, line in enumerate(rows, 1):
        net = parse_rows(line.split("|"), 10, 4)
        X = outputs(10, net)
        for m, group in ((9, alternatives(10, X)), (10, labels(10, X))):
            choices = maximal(group, m+1)
            require(choices, "missing labelings")
            prev = states[m]
            states[m] = choices if prev is None else intersect(prev, choices, m+1)
        print("Example", j, "image", len(X), "remaining", len(states[9]),
              len(states[10]), flush=True)
    counts = {9: {15: 18, 16: 34, 17: 316, 18: 656, 19: 1098},
              10: {17: 26, 18: 68, 19: 323}}
    for m, A in states.items():
        require(Counter(map(int.bit_count, A)) == counts[m], "intersection counts")
        completions(m, set(A))


def completions(m, states):
    """Check actual ordinary suffixes, then cover all retained intersections."""
    require(reverse(8, EIGHT) == EIGHT, "left polarity")
    n = m+8
    rows = (ROOT/f"networks/common{m}.txt").read_text().splitlines()
    require(len(rows) == (45 if m == 9 else 10), "count of suffix examples")
    found = set()
    for line in rows:
        head, *layers = line.split("|")
        words = list(map(int, head.split()))
        Y = set(words)
        require(words == sorted(Y) and min(Y) >= 0 and max(Y) < 1 << m, "test list")
        require(encode(Y) in states and encode(Y) not in found, "unexpected test")
        found.update(labels(m, Y))
        Z = combine(8, EIGHT, Y)
        for row in parse_rows(layers, n, 6):
            Z = image_after(Z, row)
        require(Z == shape(n, ""), "failed suffix")
    require(found == states, "uncovered intersection")
    print(f"Width {m}, {len(rows)} suffixes cover {len(states)} intersections.",
          flush=True)


def audit():
    prefix = build_at(ROOT, "shortprefix")
    search = build_at(ROOT, "tenpins")
    try:
        small(prefix, search)
        obstruction()
        groups = [[UNIVERSAL], [template(i) for i in PAIR], [template(i) for i in FIVE]]
        for family, size in zip(groups, (19, 20, 22), strict=True):
            require(all(len(X) == size for X in family), "test size")
        tests = [wrap(9, g) for g in groups]
        require(len(DIRECT) == 19, "direct size")
        tests.append([DIRECT, reverse(10, DIRECT)])
        count, trials, results = sweep(prefix, search, 10, tests)
        require(count == 3169 and trials == 7039562, "ten-wire enumeration")
        first = [[sum(a[i:i+4]) for i in range(0, len(a), 4)] for a in results]
        require(first == [[7039562], [7039561, 1], [7039177, 308, 74, 1, 2],
                          [7039562]], "first successful tests")
        print("Verified first successes", first, flush=True)
    finally:
        prefix.unlink(missing_ok=True)
        search.unlink(missing_ok=True)


if __name__ == "__main__":
    audit()
