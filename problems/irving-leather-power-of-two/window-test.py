#!/usr/bin/env python3
"""Direct tests on selected lines of explicit exchange histories on 16 couples."""
from functools import cache, reduce
from operator import or_
from pathlib import Path

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

here = Path(__file__).parent
N = 16
names = range(N)
targets = {"general": [0, 28, 44], "swaps": [0, 28, 44]}
for row in (here/"window-cost.txt").read_text().splitlines():
    tag, n, _, value, *_ = row.split()
    assert int(n) == len(targets[tag])
    targets[tag].append(int(value))


def square(traded):
    # XOR rounds. Each trade exchanges the two symbols in a two by
    # two subsquare on rows a,b and columns i,i xor a xor b.
    grid = [[i ^ j for i in names] for j in names]
    if traded:
        for a, b, i in ((2, 5, 4), (1, 0, 7), (4, 3, 5), (2, 7, 0)):
            j = i ^ a ^ b
            assert grid[a][i] == grid[b][j] and grid[b][i] == grid[a][j]
            for col in (i, j):
                grid[a][col], grid[b][col] = grid[b][col], grid[a][col]
    assert all(sorted(line) == list(names) for tab in (grid, zip(*grid)) for line in tab)
    return grid


def exchanges(rounds):
    word = []
    for start, end in zip(rounds, rounds[1:]):
        todo = set(names)
        while todo:
            i = min(todo)
            cycle = []
            while i in todo:
                cycle.append(i)
                todo.remove(i)
                i = start.index(end[i])
            assert cycle[0] == i and len(cycle) >= 2
            word.append(cycle)
    return word


def members(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask -= bit


def cell(i, j):
    return 1 << (N*i+j)


def test(tag, initial, word):
    # Verify the word as given. Index both lines of every newly formed pair.
    partners = initial[:]
    m = len(word)
    done = sum(cell(i, j) for i, j in enumerate(partners))
    lines = [[] for _ in range(2*N)]
    chosen = [[] for _ in range(2*N)]
    pairs = [[], []]
    for e, move in enumerate(word):
        assert len(set(move)) == len(move) >= 2
        old = [partners[i] for i in move]
        new = old[1:]+old[:1]
        pairs[1].append(sum(cell(i, j) for i, j in zip(move, old)))
        pairs[0].append(sum(cell(i, j) for i, j in zip(move, new)))
        assert done & pairs[0][-1] == 0
        done |= pairs[0][-1]
        for a, (i, j) in enumerate(zip(move, new)):
            partners[i] = j
            for k in (i, N+j):
                lines[k].append(e)
                if a < 2:
                    chosen[k].append(e)
        assert sorted(partners) == list(names)

    def closure(rows):
        before = [1 << i for i in range(m)]
        for line in rows:
            for a, b in zip(line, line[1:]):
                before[b] |= 1 << a
        for i in range(m):
            before[i] |= reduce(or_, (before[p] for p in members(before[i])))
        return before

    down = closure(lines[:N])
    assert down == closure(lines[N:])
    up = [sum(1 << j for j in range(m) if down[j] >> i & 1) for i in range(m)]
    incomparable = [(1 << m)-1 ^ (x | y) for x, y in zip(down, up)]
    v2 = sum(x.bit_count() for x in incomparable)//2
    v3 = sum((x & incomparable[i]).bit_count() for x in incomparable for i in members(x))//6
    pure = all(len(c) == 2 for c in word)
    H = targets["swaps" if pure else "general"]

    @cache
    def labels(k):
        men, women = set(), set()
        for e in members(k):
            for c in members(pairs[0][e]):
                men.add(c//N)
                women.add(c % N)
        assert len(men) == len(women)
        outside = set(names)
        a = sum(cell(i, j) for i in men for j in women)
        b = sum(cell(i, j) for i in outside-men for j in outside-women)
        return len(men), a, b

    @cache
    def changes(mask, reverse):
        return sum(pairs[reverse][e] for e in members(mask))

    @cache
    def growth(k, larger, reverse):
        assert k & ~larger == 0
        added = larger ^ k
        for e in members(added):
            assert (up[e] if not reverse else down[e]) & k == 0
        t, core, edge = labels(k)
        formed = changes(added, reverse)
        inner = (formed & core).bit_count()
        outer = (formed & edge).bit_count()
        cost = formed.bit_count()
        return inner, outer, cost-inner-outer, cost-2*added.bit_count(), formed & core

    peak = steps = 0
    for line in {tuple(line) for line in chosen+lines}:
        d = len(line)
        if d < 7:
            continue
        n = d-6
        link = {(a, b): incomparable[line[a]] & incomparable[line[b+6]]
                for a in range(n) for b in range(n) if a <= b+6}
        x = [link[i, i].bit_count() for i in range(n)]
        y = [link[i, i+1].bit_count() for i in range(n-1)]
        for i in range(n):
            for j in range(i+1, n+1):
                assert sum(max(16, v) for v in x[i:j]) <= H[j-i]
        peak = max(peak, sum(max(16, v) for v in x))
        for (a, b), k in link.items():
            assert k == reduce(int.__and__, (incomparable[e] for e in line[a:b+7]))
            size = k.bit_count()
            t, core, _ = labels(k)
            s = 8+a-b
            assert t <= s and size*2 <= t*(t-1)
            if a >= b:
                lower = sum(x[b:a+1])-sum(y[b:a])
            else:
                lower = max(0, sum(y[a:b])-sum(x[a+1:b]))
            assert lower <= size
            used = changes(k, 0)
            assert used & ~core == 0
            for reverse in (False, True):
                reach = min(b if reverse else n-1-a, 14-s)
                last = weighted = first = past = 0
                inside = 0
                for r in range(1, reach+s-t+1):
                    u = max(0, r-s+t)
                    p = link[a, b-u] if reverse else link[a+u, b]
                    q, o, c, e, inner = growth(k, p, reverse)
                    assert o <= r*(r-1) and last <= q and inside & ~inner == 0
                    weighted += r*(q-last)
                    if r == 1:
                        first = q
                        assert p.bit_count() <= size+first+1
                    assert c+first <= 2*r*r+2*weighted+e
                    assert c <= 2*r*r+weighted+r*(o+e)
                    if r >= 2:
                        assert (2*r+1)*(size+q) >= 2*p.bit_count()+2*past+size+first-r*(3*r-1)
                        if pure:
                            assert (r+1)*(size+q) >= 2*p.bit_count()+past-r*(r*r+2*r-1)
                    last, inside = q, inner
                    past += size+q
                    steps += 1
                assert not (used & inside)
                used |= inside
            assert used.bit_count() <= t*(t-1)
    print(tag, "events", m, "pairs", done.bit_count(), "v2", v2,
          "v3", v3, "peak", peak, "stages", steps, flush=True)
    return v2, v3


def support_test(n):
    # The child must have support at most s-1 for the single-extension
    # inequality with parameter s. It is incorrect to take s to be the
    # actual parent support if both supports have the same size.
    events = [(0, i) for i in range(1, n-2)]+[(n-2, n-1)]
    pi = list(range(n))
    met = set(enumerate(pi))
    past = [set() for _ in events]
    for e, (a, b) in enumerate(events):
        pi[a], pi[b] = pi[b], pi[a]
        for i in (a, b):
            assert (i, pi[i]) not in met
            met.add((i, pi[i]))
        past[e].add(e)
        for f in range(e):
            if set(events[f]) & {a, b}:
                past[e] |= past[f]
    sizes = []
    for length in (n-4, n-3):
        link = [i for i in range(n-2) if all(i not in past[j] and j not in past[i]
                                              for j in range(length))]
        assert link == [n-3]
        sizes.append(len(link))
    assert 1 < sum(sizes) <= 3
    print(n, "couples, equal supports 2, sizes 1 and 1, ambient bounds 3 and 2")


def double_return():
    # A three-cycle can end two runs at the same new core partnership
    # even in the first stage. The core participants have labels 0,1,2.
    pi = list(range(4))
    seen = set(enumerate(pi))
    charged = []
    for cycle in ((0, 1, 2), (0, 1, 2, 3), (0, 2, 3)):
        old = pi[:]
        for i, man in enumerate(cycle):
            woman = old[cycle[(i+1) % len(cycle)]]
            assert (man, woman) not in seen
            seen.add((man, woman))
            if man < 3 and woman < 3 and old[man] == 3 and old[3] == woman:
                charged.append((man, woman))
                assert len(cycle) > 2
            pi[man] = woman
    assert charged == [(2, 1)]
    print("four couples, double charge at", charged[0])


def starts_test():
    # Check the cap on the count of r+1 windows with prescribed starts.
    def check(d, r, i, a):
        exact = sum(i-r <= t <= i-a for t in range(1, d-r+1))
        proposed = max(0, min(d-i+1, r-a+1, i-a))
        assert exact == min(proposed, d-r)
        return exact, proposed
    assert check(9, 6, 5, 1) == (3, 4)
    cases = 0
    for d in range(11, 16):
        for r in (5, 6):
            for i in range(1, d+1):
                for a in range(1, 18):
                    x, y = check(d, r, i, a)
                    assert x == y
                    cases += 1
    print("rank-window count", cases, "cases at lengths 11 to 15")


if __name__ == "__main__":
    starts_test()
    support_test(5)
    support_test(6)
    double_return()
    rounds = square(False)
    binary = exchanges(rounds)
    assert test("binary", rounds[0], binary)[1] == 17592
    test("omission", rounds[0], binary[:-1])
    # The last swap in the first layer and the chosen swap in the second
    # share one man. Compose them into a 3-cycle and retain the full suffix.
    assert binary[7] == [14, 15]
    other = next(i for i in range(8, 16) if 14 in binary[i])
    partner = next(i for i in binary[other] if i != 14)
    combined = binary[:7]+[[14, partner, 15]]+binary[8:other]+binary[other+1:]
    test("triple", rounds[0], combined)
    alternate = square(True)
    test("trades", alternate[0], exchanges(alternate))
    cyclic = [[(i+j) % N for i in names] for j in names]
    test("cyclic", cyclic[0], exchanges(cyclic))
