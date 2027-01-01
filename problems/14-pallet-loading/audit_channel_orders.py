"""Independent exhaustive reachability without a scan, route or swap schedule.

A state is the tuple of exact (height, phase) letters. A cut class retains
the lower endpoints and phases of the continuing letters. For the no-change
calculation it also retains the A count inside each complementary gap.
"""

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

from collections import Counter, defaultdict
from itertools import groupby

stats = Counter()


def words(h, a, b):
    if h == 0:
        yield ()
        return
    for size, w in [(a, b), (b, a)]:
        if h >= size:
            for tail in words(h - size, a, b):
                for p in range(w):
                    yield ((size, p),) + tail


def cls(word, a, b, x):
    y = 0
    keep = []
    split = []
    count = 0
    for h, r in word:
        w = a + b - h
        if x % w != r:
            keep.append((y, h, r))
            split.append(count)
            count = 0
        elif h == a:
            count += 1
        y += h
    split.append(count)
    return tuple(keep), tuple(split)


def collapse(w, mod):
    stack = []
    for letter in w:
        stack.append(letter)
        if len(stack) >= mod and stack[-mod:] == [letter] * mod:
            del stack[-mod:]
    return tuple(stack)


def labels(w, a, b):
    A = tuple(r for h, r in w if h == a)
    B = tuple(r for h, r in w if h == b)
    core = (collapse(A, b), collapse(B, a))
    r = sum(1 for d in (A, B) for _ in groupby(d))
    return (A, B), core, r


def masks(rows):
    rows = list(rows)
    sets = defaultdict(int)
    for i, value in enumerate(rows):
        sets[value] |= 1 << i
    return [sets[value] for value in rows]


def classes(seq):
    groups = defaultdict(list)
    for i, s in enumerate(seq):
        groups[s].append(i)
    return [v for v in groups.values() if len(v) > 1]


def pass_one(states, groups):
    for c in groups:
        acc = 0
        for j in c:
            acc |= states[j]
        for j in c:
            states[j] = acc


def exhaustive(H, a, b):
    P = a * b
    C = list(words(H, a, b))
    if not C:
        return
    data = [labels(w, a, b) for w in C]
    n = len(C)
    raw = masks(d[0] for d in data)
    reduced = masks(d[1] for d in data)
    runs = [d[2] for d in data]
    m = max(runs)
    below = [sum(1 << i for i, q in enumerate(runs) if q <= r) for r in range(m + 1)]
    allclasses = []
    limited = []
    for x in range(P):
        signatures = [cls(w, a, b, x) for w in C]
        allclasses.append(classes(s[0] for s in signatures))
        limited.append(classes(signatures))
    for L in range(P):
        free = [1 << i for i in range(n)]
        exact = free[:]
        for period in range(2 * m + 2):
            for i in range(n):
                assert not free[i] & ~reduced[i]
                assert not exact[i] & ~raw[i]
                if period >= runs[i] - 1:
                    assert exact[i] == raw[i]
                allowance = min(m, period - runs[i] - 1)
                if allowance >= 0:
                    assert not reduced[i] & below[allowance] & ~free[i]
            if free == reduced and exact == raw:
                stats["worst needed periods"] = max(period, stats["worst needed periods"])
                break
            for k in range(1, P + 1):
                pass_one(free, allclasses[(L + k) % P])
                pass_one(exact, limited[(L + k) % P])
            stats["period steps"] += 1
        assert free == reduced and exact == raw
        stats["same raw pairs"] += sum(s.bit_count() for s in raw)
        stats["same reduced pairs"] += sum(s.bit_count() for s in reduced)
        stats["ordered pairs"] += n * n
        stats["start offsets"] += 1
    stats["states"] += len(C)
    stats["boards"] += 1


if __name__ == "__main__":
    for a, b, end in [(1, 2, 8), (1, 3, 6), (2, 3, 12), (2, 5, 9), (3, 4, 13)]:
        for h in range(1, end + 1):
            exhaustive(h, a, b)
    print(dict(stats))
    print("PASS")
