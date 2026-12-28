"""Local finite checks for two-layer test sets, including a sharp 18-wire example.

Run with Python 3.10 or later. Each word is an integer, wire 1 its low bit.
Each program assertion is essential, so do not run with -O.
"""
from collections import Counter
from itertools import combinations, product


def layers(ports):
    if not ports:
        yield ()
        return
    a, *tail = ports
    yield from layers(tail)
    for b in tail:
        for rest in layers([v for v in tail if v != b]):
            yield ((a, b),) + rest


def chain(n):
    return {((1 << n) - (1 << k)) for k in range(n + 1)}


def run(x, gates):
    for i, j in gates:
        if x & (1 << i) and not x & (1 << j):
            x ^= (1 << i) | (1 << j)
    return x


def all_subsets(xs):
    for k in range(len(xs) + 1):
        yield from combinations(xs, k)


def square_ordered(n, extra):
    known = chain(n)
    goal = known.union(extra)
    while goal != known:
        new = {x for x in goal - known if any(
            x ^ (1 << i) in known and x ^ (1 << j) in known and
            x ^ (1 << i) ^ (1 << j) in known
            for i in range(n) for j in range(n)
            if (x >> i) & 1 and not (x >> j) & 1)}
        if not new:
            return False
        known.update(new)
    return True


def accepted(n):
    pairs = list(product(layers(list(range(n))), repeat=2))
    answers = []
    for a, b in pairs:
        ends = {w for w in range(1 << n) if run(w, a+b) in chain(n)}
        answers.append(ends)
    return pairs, answers


def measure(extra, answers):
    full = set(extra)
    reject = [ok for ok in answers if not full <= ok]
    for words in all_subsets(sorted(extra)):
        if all(not set(words) <= ok for ok in reject):
            return len(words)
    raise AssertionError("full set was not a test")


def small():
    pairs, answers = accepted(4)
    assert len(pairs) == 100
    counts = Counter()
    for extra in all_subsets(sorted(set(range(16)) - chain(4))):
        if not any(set(extra) <= ok for ok in answers):
            continue
        if not square_ordered(4, extra):
            continue
        m = measure(extra, answers)
        counts[m] += 1
        if m >= 5:
            assert extra == (1, 3, 4, 5, 7, 13)
    assert counts == {0: 1, 1: 3, 2: 7, 3: 43, 4: 91, 5: 1}
    restricted = [p for p, ok in zip(pairs, answers) if {3, 4, 13} <= ok]
    assert len(restricted) == 4
    assert all(len(a) == len(b) == 2 for a, b in restricted)
    print("Width 4. Minimum test counts", dict(sorted(counts.items())))
    print("The three words 3, 4 and 13 force two perfect matchings.")


# Each window contains its central block and zero, one or two buffer wires.
# Indices below are zero-based. The listed comparisons are sequential.
left = [(2, 3), (0, 1), (1, 3)]
right = [(3-j, 3-i) for i, j in left]
middle = [(4, 5), (3, 4), (4, 5), (2, 3), (1, 3), (0, 1), (1, 3),
          (3, 5), (0, 2)]
four = [(0, 3), (1, 2)]
blocks = {
    "L": (0, 3, 1, left, {1, 2, 3}, 3),
    "R": (1, 3, 0, right, {1, 3, 5}, 3),
    "M": (1, 4, 1, middle, {1, 3, 4, 5, 7, 13}, 5),
    "Q": (0, 4, 0, four, {4, 6, 9, 13}, 4),
}


def embed(n, start, width, word):
    return ((1 << n) - (1 << (start + width))) | (word << start)


def local():
    for name, (l, width, r, gates, extra, minimum) in blocks.items():
        n = l + width + r
        goal = chain(n) | {embed(n, l, width, w) for w in extra}
        assert {run(v, gates) for v in range(1 << n)} == goal
        guards = ([(0, 1)] if l else []) + ([(n-2, n-1)] if r else [])
        assert {run(v, gates) for v in range(1 << n) if run(v, guards) == v} == goal
        pairs, answers = accepted(width)
        assert any(extra <= ok for ok in answers)
        assert measure(extra, answers) == minimum
        print(name, "block", sorted(extra), "minimum", minimum)


def construction(n):
    m, residue = divmod(n - 6, 4)
    first, last = [("L","R"), ("L","Q"), ("Q","Q"), ("L","LR")][residue]
    pattern = first + m * "M" + last
    windows, finish, gates, goal = [], [[], []], [], chain(n)
    offset = cost = 0
    for name in pattern:
        l, width, r, schedule, extra, size = blocks[name]
        windows.append(range(offset-l, offset+width+r))
        gates += [(i+offset-l, j+offset-l) for i, j in schedule]
        goal.update(embed(n, offset, width, w) for w in extra)
        pairs, answers = accepted(width)
        pair = next(p for p, ok in zip(pairs, answers) if extra <= ok)
        for acc, row in zip(finish, pair):
            acc.extend((i+offset, j+offset) for i, j in row)
        cost += size
        offset += width
    assert offset == n and cost == n+m
    assert all(0 <= i < j < n for i, j in gates)
    sweep = [(i, j) for i, j in combinations(range(n), 2)
             if not any(i in w and j in w for w in windows)]
    return sweep, gates, finish, goal, cost


def full(n):
    sweep, gates, finish, goal, cost = construction(n)
    # Bit x of column i is the bit on wire i for original input x.
    ones = (1 << (1 << n)) - 1
    z = [(ones // ((1 << (1 << i)) + 1)) << (1 << i) for i in range(n)]
    def apply(row):
        for a, b in row:
            z[a], z[b] = z[a] & z[b], z[a] | z[b]
    for rnd in range(1 + n*(n-1)//2):
        prev = z.copy()
        apply(sweep)
        if z == prev:
            break
    else:
        raise AssertionError("sweeps did not stabilize")
    apply(gates)
    hit = 0
    for word in goal:
        matched = ones
        for i, col in enumerate(z):
            matched &= col if (word >> i) & 1 else ~col
        assert matched and not (hit & matched)
        hit |= matched
    assert hit == ones
    for row in finish:
        assert all(0 <= i < j < n for i, j in row)
        assert len({i for e in row for i in e}) == 2 * len(row)
        apply(row)
    assert all(not (a & ~b) for a,b in zip(z, z[1:]))
    print(n, "wires,", len(goal), "cut words,", 1 << n, "inputs, minimum", cost)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions are required")
    small()
    local()
    for n in range(6, 19):
        full(n)
