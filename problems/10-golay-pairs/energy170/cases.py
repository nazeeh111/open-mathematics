"""All filter inputs and terminal selector tests, using exact integers."""
from itertools import product
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import golay_support as gs
from signs_mod8 import classify

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def divrem(x, y):
    """Euclidean division of low-order-first lists over F_5."""
    x = [i % 5 for i in x]
    q = [0] * max(0, len(x) - len(y) + 1)
    assert y and y[-1] % 5
    while x and not x[-1]:
        x.pop()
    while len(x) >= len(y):
        k = len(x) - len(y)
        c = x[-1] * pow(y[-1], -1, 5) % 5
        q[k] = c
        for j, a in enumerate(y):
            x[k+j] = (x[k+j] - c*a) % 5
        while x and not x[-1]:
            x.pop()
    return q, x


def reduced(x, y):
    a, b = x, y
    while b:
        a, b = b, divrem(a, b)[1]

    def one(v):
        r, rem = divrem(v, a)
        assert not rem and r and r[0] and r[-1]
        return ''.join(str(t * pow(r[0], -1, 5) % 5) for t in r)

    p, q = one(x), one(y)
    assert len(p) == len(q) and len(p) > 1
    return p, q


def complementary(x, y):
    return (len(x) == len(y) and sum(c*c for row in (x, y) for c in row) == 10
            and all(sum(a*b for row in (x, y) for a, b in zip(row, row[k:])) == 0
                    for k in range(1, len(x))))


def primitive():
    """All orientations of the primitive, unaligned weight-ten list."""
    ans = set()
    path = HERE.parent / 'ternary' / 'pairs.tsv'
    source = 0
    for line in path.read_text().splitlines()[1:]:
        w, size, f, g, count = line.split()
        if w != "10":
            continue
        source += 1
        x, y = [[{'0': 0, '+': 1, '-': -1}[c] for c in row] for row in (f, g)]
        assert int(size) == len(x) and complementary(x, y)
        for a, b in product((x, x[::-1]), (y, y[::-1])):
            for r, t in ((a, b), (b, a)):
                p, q = reduced(r, t)
                # Flipping both signs at every other site within every
                # channel preserves the masks. Choose the smaller orientation.
                def flip(word):
                    return ''.join(str(int(c) * (-1)**i % 5) for i, c in enumerate(word))
                ans.add(min((p, q), (flip(p), flip(q))))
    assert source == 8 and len(ans) == 28
    return sorted(ans)


def exceptional():
    """Integer entries of magnitude two on the small residual supports."""
    rows = [([1, 2], [1, -2]), ([2, 1], [2, -1])]
    for size in (4, 5):
        for i, j, k in product(range(1, size-1), repeat=3):
            if i == j:
                continue
            for a, b, c, end in product((-1, 1), repeat=4):
                x, y = [0]*size, [0]*size
                x[0] = y[0] = 1
                x[-1], y[-1] = end, -end
                x[i], x[j], y[k] = a, 2*b, c
                if complementary(x, y):
                    rows.append((x, y))
    assert len(rows) == 18
    ans = set()
    for x, y in rows:
        assert complementary(x, y)
        for a, b in ((x, y), (y, x)):
            ans.add(reduced(a, b))
    assert len(ans) == 10
    return sorted(ans)


def filters():
    return {f"{key}{i:02}": pair
            for key, group in (("P", primitive()), ("E", exceptional()))
            for i, pair in enumerate(group, 1)}


def forced(s, a, g):
    """Check the magnitude recurrence only on the known initial blocks."""
    active = []
    for i in range(a+g):
        occupied = (i//s) % 2 == 0
        opposite = i >= a and active[i-a]
        if opposite and not occupied:
            return False
        active.append(occupied and not opposite)
    return True


def triples(n):
    m = n//2
    return [(s, a, g) for s in range(1, m)
            for a in range(1, m-s)
            for g in range(1, m-s-a) if a != g and a != 2*g]


def blocks(n):
    m = n//2
    return {''.join(str(1-(i//s) % 2) for i in range(m))
            for s in range(1, m+1)}


def complete(word):
    return word + ''.join(str(1-int(i)) for i in reversed(word))


def final(n, word):
    """Return mask, inverse mask and exact disposition for this orientation."""
    assert len(word) == n//2 and word[0] == '1' and set(word) <= {'0', '1'}
    s = int(complete(word)[::-1], 2)
    h, j = 1 << (n-1), (1 << n)-1
    assert s ^ gs.star(s, n) == j
    x = gs.inverse(s, j)
    if x is None:
        return f"{s:x}", "-", "nonunit", 0
    t = gs.remainder(x << (n-1), j)
    if not t & 1:
        t ^= j
    assert gs.remainder(gs.product(t, s) ^ h, j) == 0
    if gs.product(t, s) ^ gs.product(j, s & t) ^ h:
        return f"{s:x}", f"{t:x}", "identity", 0
    assert t ^ gs.star(t, n) == j
    status, value = classify(n, s, t, 16)
    return f"{s:x}", f"{t:x}", status, value
