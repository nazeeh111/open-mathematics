"""Checks that do not import the recovery algorithm or the completion search."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product
from pathlib import Path


def check_table(path):
    strings = Path(path).read_text(encoding="ascii").splitlines()
    assert len(set(strings)) == len(strings) == 1104
    assert "000012222" not in strings
    assert all(len(s) == 9 and set(s) <= set("012") and
               sum(map(int, s)) == 9 for s in strings)
    strings.append("000012222")
    # For every ordered choice of two four-sets, find a probe directly
    # by intersecting the appropriate lists of matching symbols.
    masks = {(i, c): sum(1 << j for j, s in enumerate(strings) if s[i] == c)
             for i in range(9) for c in "012"}
    counts = Counter()
    for a in map(set, combinations(range(9), 4)):
        for b in map(set, combinations(range(9), 4)):
            valid = (1 << len(strings)) - 1
            for i in a | b:
                valid &= masks[i, "1" if i in a & b else "2" if i in a else "0"]
            assert valid
            counts[len(a & b)] += 1
    assert list(counts[r] for r in range(5)) == [630, 5040, 7560, 2520, 126]

    # Connectivity from the sorted test, swapping two original bits.
    words = {s.translate(str.maketrans({"0": "00", "1": "01", "2": "11"}))
             for s in strings}
    seed = "0" * 9 + "1" * 9
    words.remove(seed)
    todo = [seed]
    while todo:
        x = todo.pop()
        for i, j in combinations(range(18), 2):
            if x[i] != x[j]:
                y = x[:i] + x[j] + x[i + 1:j] + x[i] + x[j + 1:]
                if y in words:
                    todo.append(y)
                    words.remove(y)
    assert not words


def fano():
    """Check the seven-point incidence calculations in the equality case."""
    def shifts(digits):
        return [frozenset((int(c) + i) % 7 for c in digits) for i in range(7)]

    u = frozenset(range(7))
    left, right = shifts("013"), shifts("023")
    assert not set(left) & set(right)

    def third(system, edge):
        line, = [r for r in system if edge <= r]
        c, = line - edge
        return c

    for system in [left, right]:
        for pair in combinations(u, 2):
            third(system, frozenset(pair))
    forced = set()
    for two in right:
        zero, = [r for r in left if r.isdisjoint(two)]
        point, = u - two - zero
        forced.add((two, zero, point))
        for pair in combinations(two, 2):
            a = frozenset(pair)
            f = third(left, a)
            b, = [frozenset(p) for p in combinations(zero, 2)
                  if f in p and third(right, frozenset(p)) in a]
            forced.add((a | (b - {f}), u - a - b, f))
    assert len(forced) == 28
    assert len({a for a, _, _ in forced}) == len({b for _, b, _ in forced}) == 28
    named = [("023", "156", 4), ("236", "014", 5),
             ("035", "246", 1), ("012", "345", 6)]
    assert forced == {(x, y, (c + i) % 7) for a, b, c in named
                      for i, (x, y) in enumerate(zip(shifts(a), shifts(b)))}
    for c in u:
        for x, y in combinations(u - {c}, 2):
            missing = not any({x, y} <= a for a, _, j in forced if j == c)
            assert missing == ((x + y - 2 * c) % 7 == 0)
    # All Fano systems are isomorphic. Enumerate the disjoint ones
    # in these coordinates and check the stated change of labels.
    def permute(system, p):
        return frozenset(frozenset(p[i] for i in line) for line in system)
    systems = set()
    orbit = set()
    for p in permutations(range(7)):
        image = permute(left, p)
        if not image.intersection(left):
            systems.add(image)
        if image == frozenset(left):
            orbit.add(permute(right, p))
    assert orbit == systems and len(orbit) == 8
    return len(forced)


@lru_cache(maxsize=None)
def matchings(n):
    """Insert the largest vertex as an isolate or one new pair."""
    if n < 2:
        return ((),)
    out = list(matchings(n - 1))
    for i in range(n - 1):
        translate = tuple(j for j in range(n - 1) if j != i)
        for row in matchings(n - 2):
            out.append(tuple((translate[x], translate[y]) for x, y in row)
                       + ((i, n - 1),))
    return tuple(out)


def literal(x, row):
    y = list(x)
    for i, j in row:
        y[i], y[j] = sorted((x[i], x[j]))
    return tuple(y)


def direct_counts(n, d, k):
    """No search pruning. Quotient the whole product by its transcripts."""
    source = list(product([0, 1], repeat=n))
    ids = [q for q, x in enumerate(source) if x.count(0) == k]
    rows = matchings(n)
    maps = {row: bytes(int("".join(map(str, literal(x, row))), 2)
                       for x in source)
            for row in rows}
    target = bytes(int("".join(map(str, sorted(x))), 2) for x in source)
    first = tuple((i, i + 1) for i in range(0, n - 1, 2))
    assert first in maps and n <= 6
    def part(image):
        return bytes(image[i] for i in ids)

    @lru_cache(maxsize=10000)
    def next_images(image):
        return tuple(bytes(action[j] for j in image) for action in maps.values())

    # All tests of the chosen level have the same target.
    good = part(target)
    half = set()
    full = set()
    schedule = 0

    def visit(history, x):
        nonlocal schedule
        if len(history) == d - 1:
            for y in next_images(x):
                schedule += 1
                if part(y) == good:
                    half.add(history)
                    if y == target:
                        full.add(history)
        else:
            for y in next_images(x):
                visit(history + (part(y),), y)
    visit((part(maps[first]),), maps[first])
    assert schedule == len(rows)**(d - 1)
    next_images.cache_clear()
    return len(half), len(full), schedule
