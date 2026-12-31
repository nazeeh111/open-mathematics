"""Direct checks of binary comparators, cut images and inclusion covers.

Wires in a row are numbered from 1. In a packed word, bit 0 is wire 1.
A packed column has a separate bit for every input, including the two constants.
"""
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent


def require(ok, message):
    if not ok:
        raise ValueError(message)


def matching(n, pairs):
    busy = set()
    for i, j in pairs:
        require(1 <= i < j <= n, f"bad order or index {(i, j)}")
        require(i not in busy and j not in busy, f"overlap at {(i, j)}")
        busy.update((i, j))


def read(text, n, depth):
    rows = []
    for line in text.splitlines():
        row = []
        for item in line.split():
            require(re.fullmatch(r"[1-9][0-9]*,[1-9][0-9]*", item), f"bad pair {item}")
            row.append(tuple(map(int, item.split(","))))
        matching(n, row)
        rows.append(tuple(row))
    require(len(rows) == depth, "wrong depth")
    return tuple(rows)


def act(x, row):
    """Simultaneous updates, all read from x."""
    change = 0
    for i, j in row:
        if (x >> (i-1)) & 1 and not (x >> (j-1)) & 1:
            change |= (1 << (i-1)) | (1 << (j-1))
    return x ^ change


def image(n, rows):
    """Return the image, and the number of distinct outputs after each layer."""
    words = range(1 << n)
    counts = []
    for row in rows:
        matching(n, row)
        words = {act(x, row) for x in words}
        counts.append(len(words))
    return words, tuple(counts)


def cover(words, x, y):
    require(x != y and x & y == x, "need strict inclusion")
    require(x in words and y in words, "missing endpoint")
    for z in words:
        if z != x and z != y and x & z == x and z & y == z:
            raise ValueError(f"{z} lies strictly between the endpoints")
    return (x ^ y).bit_count()


def columns(n):
    values = [0]
    for i in range(n):
        shift = 1 << i
        col = (1 << shift) - 1
        col <<= shift
        while 2 * shift < (1 << n):
            shift *= 2
            col |= col << shift
        values.append(col)
    return values


def point(cols, x):
    """All original inputs giving the cut word x."""
    n = len(cols)-1
    out = (1 << (1 << n))-1
    for i, col in enumerate(cols[1:]):
        out &= col if x & (1 << i) else ~col
    return out


def packed(n, rows, evidence=None, active=False):
    """A second simulation, with no merging of identical words."""
    cols = columns(n)
    if evidence:
        at, x, y, *expected = evidence
        require(1 <= at <= len(rows) and x & y == x and x != y, "invalid cut")
    for t, row in enumerate(rows, 1):
        matching(n, row)
        for i, j in row:
            left, right = cols[i], cols[j]
            require(not active or left & ~right, f"inactive pair at layer {t}")
            cols[i], cols[j] = left & right, left | right
        if evidence and t == at:
            low, high = point(cols, x), point(cols, y)
            require(low and high, "a cover endpoint is absent")
            if expected:
                a, b = expected
                require(low == 1 << a and high == 1 << b,
                        "the two specified inputs must be the unique preimages")
            between = (1 << (1 << n))-1
            for k, col in enumerate(cols[1:]):
                if x & (1 << k):
                    between &= col
                if not y & (1 << k):
                    between &= ~col
            require(between == low | high, "extra input in the interval")
    for i in range(1, n):
        bad = cols[i] & ~cols[i+1]
        require(not bad, f"output inversion at wire {i} on input {(bad & -bad).bit_length()-1}")


def mark(n, rows):
    """Delete the small endpoint and the large endpoint in separate simulations."""
    require((1, n) in rows[0], "first pair missing")
    require(all((1, n) not in r for r in rows[1:]), "marked pair repeated")
    minus = tuple(tuple((i-1, j-1) for i, j in r if i != 1) for r in rows)
    plus = tuple(tuple((i, j) for i, j in r if j != n) for r in rows)
    for row, no_min, no_max in zip(rows, minus, plus):
        common = {(i+1, j+1) for i, j in no_min if j != n-1}
        require(common == {(i, j) for i, j in no_max if i != 1}, "different interiors")
        reserved = [i+1 for i, j in no_min if j == n-1] + [j for i, j in no_max if i == 1]
        require(len(reserved) == len(set(reserved)), "competing contacts")
        union = {(i+1, j+1) for i, j in no_min} | set(no_max)
        require(union == set(row) - {(1, n)}, "reconstruction failed")
    for side in (minus, plus):
        packed(n-1, side)
    return minus, plus


def witness(n, depth, cut, size, counts):
    data = (HERE / f"gap{n}.txt").read_text(encoding="ascii")
    rows = read(data, n, depth)
    require(sum(map(len, rows)) == size, "changed comparator count")
    mask = (1 << n) - 1
    x = 2 | (1 << (n-1))
    y = mask ^ (1 | (1 << (n-2)))
    a = 1 | (1 << (n-1))
    b = mask ^ a
    packed(n, rows, (cut, x, y, a, b), active=True)
    words, before = image(n, rows[:cut])
    gap = cover(words, x, y)
    require(gap == n-4 and before == counts[:cut], "bad gap or prefix counts")
    after = []
    for row in rows[cut:]:
        words = {act(x, row) for x in words}
        after.append(len(words))
    require(before + tuple(after) == counts, "different image counts")
    require(words == {(1 << n) - (1 << k) for k in range(n+1)}, "unsorted image")
    minus, plus = mark(n, rows)
    for key, projection in ((1, plus), (n-1, minus)):
        times = [i for i, row in enumerate(projection, 1) if any(key in pair for pair in row)]
        require(times == [cut], "unexpected endpoint use")
    print(f"{n} wires, {depth} layers, {size} active comparisons, gap {gap} at cut {cut}")
    print(f"  Two compatible projections on {n-1} wires, {1 << (n-1):,} inputs each")
    print("  Image sizes", *counts)
    return rows
