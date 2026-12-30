"""Recover the comparisons that exchange on prescribed binary inputs.

Inside this module wire numbers start at zero. A level is a number
of zeros. A bit of an integer column corresponds to one input word.
"""
from itertools import combinations, product
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def read(n, path):
    if not 1 <= n <= 18:
        raise ValueError("this checker is for widths 1 through 18")
    rows = []
    for line in Path(path).read_text(encoding="ascii").splitlines():
        used = set()
        row = []
        for entry in line.split():
            i, j = map(int, entry.split(","))
            if not 1 <= i < j <= n or i in used or j in used:
                raise ValueError("illegal pair or reused wire")
            used.update((i, j))
            row.append((i - 1, j - 1))
        rows.append(tuple(sorted(row)))
    return tuple(rows)


def label(n, k):
    return (1 << n) - (1 << k)


def row_value(x, layer):
    for i, j in layer:
        if (x >> i) & 1 and not (x >> j) & 1:
            x ^= (1 << i) | (1 << j)
    return x


def run(x, network):
    for layer in network:
        x = row_value(x, layer)
    return x


def columns(n):
    """The n columns of the full binary cube, in word order."""
    all_words = (1 << (1 << n)) - 1
    return tuple((all_words // ((1 << (1 << i)) + 1)) << (1 << i)
                 for i in range(n))


def levels(bits):
    """A bit mask for each possible zero count."""
    masks = [(1 << (1 << len(bits))) - 1]
    for x in bits:
        nxt = [0] * (len(masks) + 1)
        for k, m in enumerate(masks):
            nxt[k] |= m & x
            nxt[k + 1] |= m & ~x
        masks = nxt
    return tuple(masks)


def step(bits, layer):
    image = list(bits)
    for i, j in layer:
        image[i] = bits[i] & bits[j]
        image[j] = bits[i] | bits[j]
    return tuple(image)


def transcript(bits, network, mask):
    states = [tuple(col & mask for col in bits)]
    for row in network:
        states.append(step(states[-1], row))
    return tuple(states)


def recover(before, after):
    """Recover the active pairs without access to the actual layer.

    The change list of a losing wire determines possible partners. Check
    the whole transition, including words outside the change list.
    """
    losses, gains = {}, {}
    if len(before) != len(after):
        raise ValueError("width changed")
    for i, (x, y) in enumerate(zip(before, after)):
        if x & ~y and y & ~x:
            raise ValueError("one site changed in both directions")
        if x != y:
            groups = losses if x & ~y else gains
            groups.setdefault(x ^ y, []).append(i)
    if losses.keys() != gains.keys():
        raise ValueError("unpaired changes")
    edges = []
    for changed, left in losses.items():
        right = gains[changed]
        if not 1 <= len(left) == len(right) <= 2:
            raise ValueError("change multiplicity")
        options = [right] if len(right) == 1 else [right, right[::-1]]
        legal = [tuple(zip(left, order)) for order in options
                 if all(i < j and before[i] & ~before[j] == changed
                        for i, j in zip(left, order))]
        if len(legal) != 1:
            raise ValueError("impossible transition or insufficient tests")
        edges.extend(legal[0])
    if step(before, edges) != tuple(after):
        raise ValueError("incorrect reconstruction")
    return tuple(sorted(edges))


def visible(rows):
    return tuple(recover(x, y) for x, y in zip(rows, rows[1:]))


def central_word(digits):
    # Pair symbols 0,1,2 denote 00,01,11 in wire order.
    return sum((0, 2, 3)[a] << (2 * i) for i, a in enumerate(digits))


def digit_word(line):
    if len(line) != 9 or any(x not in "012" for x in line):
        raise ValueError("expected nine pair symbols")
    return tuple(map(int, line))


def connected(words, n):
    """Every test reaches a sorted word by exchanges or one-bit steps."""
    anchors = {label(n, k) for k in range(n + 1)}
    pending = set(words) - anchors
    stack = list(anchors)
    while stack:
        x = stack.pop()
        for i in range(n):
            y = x ^ (1 << i)
            if y in pending:
                pending.remove(y)
                stack.append(y)
            if not (x >> i) & 1:
                continue
            for j in range(n):
                if not (x >> j) & 1:
                    z = y | (1 << j)
                    if z in pending:
                        pending.remove(z)
                        stack.append(z)
    return not pending


def subsets(n, size):
    return [sum(1 << i for i in s) for s in combinations(range(n), size)]


def obligations(s):
    """Full size positive and negative requests among the nine pairs."""
    requests = subsets(9, s)
    for plus in requests:
        for minus in requests:
            yield plus, minus


def probes():
    path = Path(__file__).with_name("balanced.txt")
    strings = path.read_text(encoding="ascii").splitlines()
    assert strings == sorted(set(strings))
    tests = [digit_word(line) for line in strings]
    assert all(sum(a) == 9 for a in tests)
    inputs = {central_word(a) for a in tests}
    assert connected(inputs, 18)
    anchors = {label(18, k) for k in range(19)}
    assert not inputs & anchors
    inputs.add(label(18, 9))
    cover = set()
    for x in inputs:
        # Only selections of four distinct pairs of each sign are needed.
        use = [j for j in range(9) if x & (3 << (2 * j))]
        omit = [j for j in range(9) if (~x) & (3 << (2 * j))]
        allow = sum(1 << i for i in use)
        reject = sum(1 << i for i in omit)
        for a in combinations(use, 4):
            plus = sum(1 << i for i in a)
            for b in combinations(omit, 4):
                minus = sum(1 << i for i in b)
                if (plus & ~minus) & reject:
                    continue
                if (minus & ~plus) & allow:
                    continue
                cover.add((plus, minus))
    assert cover == set(obligations(4))
    return len(tests), len(cover)


def fifth(m):
    anchors = {label(2 * m, k) for k in range(2 * m + 1)}
    tests = {central_word(a) for a in product(range(3), repeat=m)
             if 0 in a and 2 in a}
    tests.add(central_word([1] * m))
    tests -= anchors
    assert len(tests) == 3**m - 2**(m + 1) - 2 * m + 5
    assert connected(tests, 2 * m)
    return len(tests)
