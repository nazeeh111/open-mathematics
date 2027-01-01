"""Replace an arbitrary independent set of degree-five blue sites.

Read the sides of a pentagon on the side away from its parent. Every
unit is a Y (L, W) or two consecutive sides of an open strip (M).
The column flags are in reading order.
"""

from collections import Counter
from itertools import product

from cycles import ALL, partners
from tracks import L, W, X, glue, indices, pack, subset, unpack


def patterns(n):
    if not n:
        yield ""
    if n >= 1:
        for word in patterns(n - 1):
            for e in "LW":
                yield e + word
    if n >= 2:
        for word in patterns(n - 2):
            yield "M" + word


def join(n, word, flags, strips):
    """Assemble exterior labels in the order of a root or a child."""
    assert n == len(word) + word.count("M")
    if n == 4:
        out, start, end, rest = "ABCDE", "AC", "BD", "E"
    else:
        assert n == 3
        out, start, end, rest = "ABCDEF", "AB", "DE", "FC"
    bottom = "uvwx"[:n]
    parts = []
    letters = iter("abcdefghijkl")
    feed = iter(strips)
    offset = 0
    for j, char in enumerate(word):
        stop = end if j == len(word) - 1 else next(letters) + next(letters)
        if char == "M":
            t = bottom[offset : offset + 2]
            parts.append((start + t[0] + stop + t[1], unpack(next(feed))))
            offset += 2
        else:
            ports = start[0] + stop[0] + start[1] + stop[1] + bottom[offset]
            parts.append((ports, W if char == "W" else L))
            offset += 1
        if stop != end:
            start = next(letters) + next(letters)
            ports = stop[0] + start[0] + stop[1] + start[1]
            parts.append((ports, X[flags[j]]))
    assert offset == n
    parts.append((bottom + rest, ALL))
    return glue(out, *parts)


def doubled(base, flag):
    """The only pattern with two strip arguments is the root MM."""
    rows = {w: [0] * 51 for w in W}
    for a, b in product(range(51), repeat=2):
        for w in join(4, "MM", (flag,), (1 << a, 1 << b)):
            if w:
                rows[w][a] |= 1 << b
    for w, row in rows.items():
        images = {partners(a, row) for a in base}
        assert all(z & b for z in images for b in base), (w, flag)


def check(base, permitted):
    for n in (3, 4):
        count = Counter()
        for word in patterns(n):
            for flags in product(range(2), repeat=len(word) - 1):
                if any(not i and word[j:j+2] == "LL" for j, i in enumerate(flags)):
                    continue
                m = word.count("M")
                count[m] += len(base)**m
                if m == 2:
                    doubled(base, flags[0])
                    continue
                if m:
                    images = [join(n, word, flags, (1 << i,)) for i in range(51)]
                for args in product(base, repeat=m):
                    if m:
                        values = frozenset().union(*(images[i] for i in indices(args[0])))
                    else:
                        values = join(n, word, flags, ())
                    if n == 4:
                        assert values == W, (word, flags, args, W - values)
                    else:
                        k = pack(values)
                        assert any(subset(x, k) for x in permitted), (word, flags, args, k)
        print("Replaced blue", n, "products by strip count", sorted(count.items()), flush=True)
