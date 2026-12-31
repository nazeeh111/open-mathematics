"""Small exhaustive controls and independent checks of the structural examples."""
from itertools import combinations

from independent import act, cover, image, packed, read, require
from construction import bound, example

SMALL = (2, 7, 44, 581)


def all_images(n):
    """Closure under a single comparison suffices for arbitrary depth."""
    full = frozenset(range(1 << n))
    queue, seen = [full], {full}
    for words in queue:
        for i, j in combinations(range(n), 2):
            # Directly sort two coordinates of a one-set.
            a, b = 1 << i, 1 << j
            nxt = frozenset(x - a + b if x & (a | b) == a else x for x in words)
            if nxt not in seen:
                queue.append(nxt)
                seen.add(nxt)
    return queue


def covers(words):
    for x in words:
        # Minimal supersets of x in increasing cardinality.
        minimal = []
        for y in sorted(words, key=int.bit_count):
            if x == y or x & y != x or any(z & y == z for z in minimal):
                continue
            minimal.append(y)
            yield x, y


def small():
    for n, count in enumerate(SMALL, 2):
        items = all_images(n)
        require(len(items) == count, "image closure")
        for words in items:
            for x, y in covers(words):
                require(cover(words, x, y) == 1, "unexpected long cover")
    print("All images for widths 2 through 5", *SMALL)


def bits(x, n):
    return tuple((x >> i) & 1 for i in range(n))


def capacities():
    """Check simultaneous realizations of every proper sublist, by actual gates."""
    total = 0
    for n, h in ((6, 2), (7, 3), (9, 3), (10, 3), (13, 4), (17, 4), (18, 4)):
        front, _, x, y = example(n, h)
        d = bound(n, h)
        m = d+2
        # Check the domain using the actual pre-sorted lists. Additional
        # largest keys can be placed on the extra sites without exchanges.
        block = m+2
        core = [1] + list(range(3, block-1)) + [block]
        words = set()
        for k in range(m+1):
            z = sum(1 << (j-1) for j in core[k:])
            for pair in (0, 1 << (block-2), 2 | (1 << (block-2))):
                for extra in range(n-block+1):
                    pad = (1 << n) - (1 << (n-extra))
                    if extra < n-block and (z or pair):
                        continue
                    words.add(act(z | pair | pad, front[-1]))
        require(cover(words, x, y) == d, "wrong endpoints")
        if n <= 10:
            require(image(n, front)[0] == words, "reduced domain differs")
        s, t = 2, block-1
        positions = list(range(3, block-1)) + [t]

        def wanted(z):
            value = list(bits(z, n))
            value[t-1] |= value[s-1] & value[2]
            return value

        require(sum(wanted(y)[i-1] - wanted(x)[i-1] for i in positions) == d+1,
                "the simultaneous capacity is not exceeded")
        for omitted in positions:
            tail = [] if omitted == t else [[(s, omitted)], [(s, t)]]
            for z in words:
                w = z
                for row in tail:
                    w = act(w, row)
                v = wanted(z)
                require(all((w >> (i-1)) & 1 == v[i-1] for i in positions if i != omitted),
                        "a sublist of signals failed")
            total += 1
    print("Proper sublists realized by comparator networks", total)


def four():
    """Separate abstract coexistence from actual realization on the cube."""
    words = range(16)

    def pair(z):
        a, b, c, d = bits(z, 4)
        return d & (b | a & c), c | a & (b | d)

    for x in words:
        first, second = x, x
        for gate in ((1, 3), (1, 2), (2, 4)):
            first = act(first, [gate])
        for gate in ((2, 4), (1, 4), (1, 3)):
            second = act(second, [gate])
        require(pair(x) == (bits(first, 4)[1], bits(second, 4)[2]), "individual realizations")
    for x, y in covers(words):
        require(0 <= sum(pair(y))-sum(pair(x)) <= 1, "shared change")

    def symmetries(k):
        out = set()
        for i, j in combinations(range(4), 2):
            mask = (1 << i) | (1 << j)
            if all(pair(x)[k] == pair(x ^ mask)[k] for x in words if (x & mask).bit_count() == 1):
                out.add((i+1, j+1))
        return out

    require(symmetries(0) == {(1, 3)} and symmetries(1) == {(2, 4)}, "first gates")
    print("The two four-wire signals have disjoint first-gate choices")


def reject(action):
    try:
        action()
    except ValueError:
        return
    raise ValueError("a corrupted certificate passed")


def damage():
    for data in ("1,2 2,3", "1,1", "3,2", "1,4", "0,1", "1,2,3", "1,2\n1,3"):
        reject(lambda: read(data, 3, 1))
    reject(lambda: packed(3, [[(1, 2)]]))
    reject(lambda: cover({0, 1, 3}, 0, 3))
    reject(lambda: cover({0, 1, 2}, 1, 2))
    reject(lambda: cover({0, 3}, 0, 1))
    front, rest, x, y = example(6, 2)
    reject(lambda: packed(6, front+rest, (len(front), x, y, 0, 63)))
    reject(lambda: packed(6, front+rest, (len(front), 0, 63)))
    print("Thirteen malformed or false certificates rejected")
