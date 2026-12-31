"""Construct the extremal examples using one-based wires and ordinary pairs.

The initial sorting work is deliberately simple. Only the number of layers
AFTER the marked cut is prescribed. These examples do not optimize total depth.
"""
from independent import act, cover, image, matching, packed, require


def bound(n, h):
    require(n >= 2 and h >= 0, "need at least two wires and a nonnegative depth")
    if n <= 5 or h <= 1:
        return 1
    if n == (1 << h) + 1:
        return n - 5
    return min(n - 4, (1 << h) - 2)


def sort_list(sites):
    """Odd-even transposition on an increasing list of sites."""
    return [[(sites[i], sites[i+1]) for i in range(t % 2, len(sites)-1, 2)]
            for t in range(len(sites))]


def insert(rows, sites, first, start, height, early):
    """Insert the first or the last item into the other, already sorted, items.

    If early=True the last site must be available one round ahead of time.
    Both recursive calls use only contiguous groups in the specified order.
    """
    size = len(sites)
    require(size <= (1 << height) - int(early), "insufficient insertion height")
    if size == 1:
        return
    p = min(1 << (height-1), size-1)
    if first:
        rows[start].append((sites[0], sites[p]))
    else:
        rows[start].append((sites[p-1], sites[-1]))
    insert(rows, sites[:p], first, start+1, height-1, False)
    insert(rows, sites[p:], first, start+1, height-1, early)


def ending(m, h):
    """The m interior wires are 2 through m+1. Odd C sites receive t."""
    d = m - 2
    require(d >= 2 and h >= 2, "need a nontrivial gap")
    odd = list(range(3, m+1, 2)) + [m+1]
    even = [2] + list(range(4, m+1, 2))
    rows = [[] for _ in range(h)]
    early = bool(d % 2)
    insert(rows, odd, False, 0, h-1, early)
    insert(rows, even, True, 0, h-1, early)
    if early:
        rows[h-2].append((even[-1], odd[-1]))
    rows[h-1].extend(zip(even, odd))
    for row in rows:
        matching(m+2, row)
    return rows


def example(n, h):
    """Return the prefix, remaining layers and two cut words."""
    d = bound(n, h)
    if d == 1:
        return sort_list(list(range(1, n+1))), [[] for _ in range(h)], 0, 1 << (n-1)
    block = d + 4
    prefix = []
    for j in range(n, block, -1):
        prefix.extend([[(i, j)] for i in range(1, j)])
    core = [1] + list(range(3, block-1)) + [block]
    local = sort_list(core)
    local[0].append((2, block-1))
    prefix.extend(local)
    prefix.append([(1, 2), (block-1, block)])
    padding = (1 << n) - (1 << block)
    x = padding | 2 | (1 << (block-1))
    y = ((1 << n) - 1) ^ (1 | (1 << (block-2)))
    return prefix, ending(d+2, h), x, y


def ordinary(m):
    """All possible interior states, including the two exceptional ones."""
    d = m-2
    for k in range(d+1):
        core = ((1 << (d-k))-1) << (k+2)
        for s, t in ((0, 0), (0, 1), (1, 1), (1, 0)):
            if s <= t or k in (0, d):
                yield core | (s << 1) | (t << m) | (1 << (m+1))


def audit():
    # Run actual full networks, including the padding steps.
    total = 0
    for n in range(2, 19):
        for h in range(6):
            front, rest, x, y = example(n, h)
            require(len(rest) == h, "incorrect length")
            packed(n, front + rest, (len(front), x, y))
            if n <= 11:
                points, _ = image(n, front)
                require(cover(points, x, y) == bound(n, h), "construction gap")
            total += 1
    # Check all layer counts and all admissible interior widths through 64.
    count = checks = 0
    for h in range(2, 7):
        for m in range(4, (1 << h)+1):
            if m == (1 << h)-1:
                continue
            tail = ending(m, h)
            for word in ordinary(m):
                z = word
                for row in tail:
                    z = act(z, row)
                require(z == (1 << (m+2)) - (1 << (m+2-word.bit_count())), "bad insertion")
                checks += 1
            count += 1
    print(f"Full constructions checked {total}, insertion schedules {count}, states {checks}")
