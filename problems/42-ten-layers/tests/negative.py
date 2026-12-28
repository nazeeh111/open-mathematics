"""Construct the examples and replay positive and negative controls.

Run python3 -B negative.py with Python 3.10 or later.
"""
from itertools import combinations, product

from unrestricted import goal, legal, require, simulate, solve


def anchors(n):
    return {(1 << n) - (1 << k) for k in range(n + 1)}


def defects(n):
    # Key k is the zero count. Key 0 denotes the extra word ending 110.
    a = {k: ((1 << n) - (1 << k)) ^ 1 ^ (1 << k) for k in range(1, 4)}
    for k in range(4, n - 3 if n % 2 else n):
        a[k] = ((1 << n) - (1 << k)) ^ (3 << (k - 1))
    if n % 2:
        for k in range(1, 4):
            a[n - k] = ((1 << n) - (1 << (n - k))) ^ (1 << (n - k - 1)) ^ (1 << (n - 1))
    else:
        a[0] = 3 << (n - 3)
    return a


def witnesses(n):
    # Omit one defect at a time. For even n the very last adjacent inversion
    # is not needed to prove impossibility and has no omission witness.
    end = n - 4 if n % 2 else n - 1

    def alternate(l, r, phase):
        return tuple(tuple((k - 1, k) for k in range(l, r + 1) if k % 2 == p)
                     for p in (phase, 1 - phase))

    def reflect(rows):
        return tuple(tuple((n - 1 - j, n - 1 - i) for i, j in row) for row in rows)

    def add(*rows):
        return tuple(sum(x, ()) for x in zip(*rows))

    def start(omit=0):
        if not omit:
            return (((0, 2),), ((0, 1), (2, 3)))
        i, j = sorted({1, 2, 3} - {omit})
        return (((0, j),), ((0, i),))

    low = start()
    high = reflect(start()) if n % 2 else ((), ())
    for k in range(1, 4):
        rows = add(start(k), alternate(4, end, 1), high)
        yield k, rows
        if n % 2:
            yield n - k, reflect(rows)
    for k in range(4, end + 1 if n % 2 else n - 2):
        yield k, add(low, alternate(4, k - 1, 0), alternate(k + 1, end, 1), high)
    if not n % 2:
        yield 0, add(low, alternate(4, end, 0))
        yield n - 2, add(low, alternate(4, n - 3, 0),
                         (((n - 3, n - 1),), ((n - 2, n - 1),)))


def prefix(n):
    """Return a maximum first matching, the optional merge and a sweep."""
    require(n >= 8, "example too small")
    odd = n % 2

    def retain(i, j):
        if i == 0 and j <= 3:
            return False
        if j == n - 1 and i >= (n - 4 if odd else n - 3):
            return False
        return not (j == i + 1 and i >= 3 and (not odd or j <= n - 4))

    order = {(i, j) for i, j in combinations(range(n), 2) if retain(i, j)}
    first = [(0, n - 1)]
    rem = list(range(1, n - 1 if odd else n - 3))
    m = len(rem) // 2
    first += list(zip(rem[:m], rem[m:2*m]))
    require(set(first) <= order, "first comparison outside order")
    sweep = []
    if not odd:
        first.append((n - 3, n - 2))
        for i in range(n - 3):
            r, p = n - 3, n - 1
            if (i, r) in order:
                sweep += [(i, p), (i, r)]
                order.difference_update(sweep[-2:])
    sweep += sorted(order)
    require(len(first) == n // 2, "first matching")
    rows = [tuple(first)] + ([] if odd else [((0, n - 3),)])
    legal(n, rows)
    legal(n, [(e,) for e in sweep])
    return rows, sweep


def image(n):
    rows, sweep = prefix(n)
    # Enumerate exactly the possible outputs 00, 01, 11 of each first pair.
    words = {0}
    for i, j in rows[0]:
        words = {x | y for x in words for y in (0, 1 << j, (1 << i) | (1 << j))}
    for i in range(n):
        if i not in sum(rows[0], ()):
            words |= {x | (1 << i) for x in words}
    words = {simulate(x, rows[1:]) for x in words}
    for _ in range(n * (n - 1) // 2 + 1):
        old = words
        for i, j in sweep:
            a, b = 1 << i, 1 << j
            words = {x ^ (a | b) if x & a and not x & b else x for x in words}
        if words == old:
            break
    return words


def matchings(free):
    if not free:
        yield ()
        return
    i, *tail = free
    yield from matchings(tail)
    for k, j in enumerate(tail):
        for row in matchings(tail[:k] + tail[k+1:]):
            yield ((i, j),) + row


def controls():
    # Enumerate every family of tests on three and four wires. Sorted
    # words can never affect feasibility, so omit them from the enumeration.
    for n in (3, 4):
        points = sorted(set(range(1 << n)) - anchors(n))
        possible = set()
        for rows in product(matchings(range(n)), repeat=2):
            ok = [x for x in points if simulate(x, rows) == goal(n, x)]
            for k in range(len(ok) + 1):
                possible.update(combinations(ok, k))
        for k in range(len(points) + 1):
            for tests in combinations(points, k):
                require((tests in possible) == (solve(n, tests) is not None),
                        "direct and profile checks disagree")
        print("Control", n, "wires", 1 << len(points), "test families", flush=True)


def pole_checks(n, words):
    # Delete one extremum at the cut, retaining every word with that bit.
    full = (1 << n) - 1
    low = {i for i in range(n) if (full ^ (1 << i)) in words}
    high = {i for i in range(n) if (1 << i) in words}
    require(low == {0, 1} and high == {n - 2, n - 1}, "extreme positions")
    for i in sorted(low | high):
        bit = int(i in high)
        before = (1 << i) - 1
        restricted = {(x & before) | ((x >> (i + 1)) << i)
                      for x in words if ((x >> i) & 1) == bit}
        require(solve(n - 1, restricted) is not None, "individual pole failed")


def example(n):
    ex = defects(n)
    words = image(n)
    require(words == set(ex.values()) | anchors(n), "incorrect cut image")
    core = set(ex) - ({n - 1} if n % 2 == 0 else set())
    require(len(core) == len({ex[k] for k in core}) == n - 1, "core size")
    require(solve(n, [ex[k] for k in core]) is None, "unrestricted negative control")
    checked = set()
    for k, rows in witnesses(n):
        require(k in core and k not in checked and len(rows) == 2, "case coverage")
        legal(n, rows)
        failed = {x for x in words if simulate(x, rows) != goal(n, x)}
        require(failed == {ex[k]}, "omission witness failed")
        checked.add(k)
    require(checked == core, "missing omissions")
    pole_checks(n, words)
    print(n, "wires", len(words), "cut words", len(core),
          "necessary and sufficient, all four output restrictions passed", flush=True)


if __name__ == "__main__":
    controls()
    for size in range(8, 19):
        example(size)
