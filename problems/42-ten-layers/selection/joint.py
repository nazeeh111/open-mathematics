"""Test simultaneous signals on the surviving physical histories.

All integer truth tables in this file use the complete two-layer
image. Bit j is the value on word j in increasing integer order.
"""
from collections import Counter
from itertools import combinations, product

from openings import check
from signals import gate, union, record


def advance(values, row):
    result = values.copy()
    for i, j in enumerate(row):
        if i < j:
            result[i], result[j] = values[i] & values[j], values[i] | values[j]
    return result


def check_history(start, history):
    """Recheck matching requirements and the actual costs of h."""
    h, *rows = history
    needed = {h}
    for row in reversed(rows):
        for i, j in enumerate(row):
            check(j == -1 or (0 <= j < start.n and row[j] == i), "inconsistent history")
        check(all(row[i] >= 0 for i in needed), "undecided predecessor")
        needed |= {row[i] for i in needed}
    x = start.x
    for row in rows:
        x = advance(x, row)
    v = x[h]
    w = start.level
    n = start.n
    check(all(not(v & w[j]) and not(~v & w[n-j]) for j in range(6)), "selector")
    check(v & w[6] and ~v & w[n-6], "both costs must be six")
    return v


def partners(row, i):
    if row[i] != -1:
        return [row[i]]
    return [j for j, k in enumerate(row) if k == -1]


def fourth(start, third, fourth_row):
    """All single positions at time four, with both required matchings."""
    n = start.n
    x = start.x
    options = [[] for _ in x]
    for i, a in enumerate(x):
        for j in partners(third, i):
            r = union(third, gate(n, i, j))
            options[i].append((a & x[j] if i < j else a | x[j], r))
    result = [[] for _ in x]
    for i in range(n):
        for j in partners(fourth_row, i):
            if j < i:
                continue
            row = union(fourth_row, gate(n, i, j))
            if i == j:
                result[i].extend((x, a, row) for x, a in options[i])
            else:
                for (v, a), (w, b) in product(options[i], options[j]):
                    together = union(a, b)
                    if together is not None:
                        result[i].append((v & w, together, row))
                        result[j].append((v | w, together, row))
    return result


def candidates(start, history, fourth_options, zeros, ones):
    """Find g at time five, zero on 'zeros' and one on 'ones'."""
    h, r3, r4, r5, r6 = history
    results = set()
    # The other outputs of the two required comparisons in layer five.
    x = advance(advance(advance(start.x, r3), r4), r5)
    for i, j in enumerate(r5):
        if j != -1 and r6[i] == -1 and not (x[i] & zeros or ~x[i] & ones):
            results.add((i, r3, r4, r5))

    # Unused ports. For a minimum both inputs must be one on 'ones'.
    # For a maximum both must be zero on 'zeros'.
    left, right = [], []
    for i, j in enumerate(r5):
        if j != -1:
            continue
        for value, a, b in fourth_options[i]:
            low, high = value & zeros, ~value & ones
            if not low and not high:
                results.add((i, a, b, union(r5, gate(start.n, i, i))))
            if not high:
                left.append((i, a, b, low))
            if not low:
                right.append((i, a, b, high))

    for take, options in ((min, left), (max, right)):
        for (i, a, b, x), (j, c, d, y) in combinations(options, 2):
            if i == j or x & y:
                continue
            u, v = union(a, c), union(b, d)
            if u is not None and v is not None:
                results.add((take(i, j), u, v, union(r5, gate(start.n, i, j))))
    return sorted(results)


def possible(start, h, companion, r6, must_one, must_zero):
    """Can any signal on another wire at time seven pass the test?

    Keep the specified decisions but relax simultaneous realizability of
    the other columns. This deliberate enlargement is used only to reject.
    """
    if must_one & must_zero:
        return False
    g, *rows = companion
    mask = must_one | must_zero
    current = [{x & mask} for x in start.x]
    for row in rows:
        new = [set() for _ in current]
        for i in range(start.n):
            for j in partners(row, i):
                if i == j:
                    new[i].update(current[i])
                elif i < j:
                    for a, b in product(current[i], current[j]):
                        new[i].add(a & b)
                        new[j].add(a | b)
        current = new
    # g is idle in the reduced sixth row. h is the minimum output.
    other = r6[h]
    check(h < other and r6[g] == -1, "sixth matching")
    column, = current[h]
    partner, = current[other]
    available = {column | partner}
    remaining = [i for i in range(start.n) if i not in {g,h,other}]
    for i in remaining:
        available.update(current[i])
    for i, j in combinations(remaining, 2):
        for a, b in product(current[i], current[j]):
            available.add(a & b)
            available.add(a | b)

    # Either output of the seventh comparison is allowed. An unpaired
    # column can also pass, so a single empty set of errors suffices.
    for upper in (False, True):
        errors = set()
        for x in available:
            if upper:
                if x & must_zero:
                    continue
                error = ~x & must_one
            else:
                if ~x & must_one:
                    continue
                error = x & must_zero
            if not error or any(not (old & error) for old in errors):
                return True
            errors.add(error)
    return False


def tests(start, h_value, g_value, low_pins):
    """Values required of the layer-seven partner of the lower child."""
    w = start.level
    check(start.n == 15 and low_pins in (1,2), "mixed slice")
    high_pins = 3-low_pins
    boundary = w[15-6+low_pins]    # six zeroes in the original word
    return (w[12] | (boundary & ~g_value),
            w[8-high_pins] | (boundary & g_value) | (w[9] & h_value))


def eliminate(start, history):
    h, r3, r4, _, r6 = history
    hv = check_history(start, history)
    opt = fourth(start, r3, r4)
    w = start.level
    count = Counter()
    if start.n == 14:
        # A constant companion is impossible since both costs equal six.
        check(not candidates(start, history, opt, hv & w[6], ~hv & w[8]),
              "fourteen-wire companion")
        return count
    check(start.n == 15, "unexpected selector width")
    for low in (1,2):
        high = 3-low
        # The term on level one (or fourteen) excludes a second minimum
        # certificate with overlap two, already ruled out at width 14.
        zeros = (hv & w[8-high]) | w[1 if low == 1 else 0]
        ones = (~hv & w[15-8+low]) | w[14 if low == 2 else 15]
        for companion in candidates(start, history, opt, zeros, ones):
            i, *rows = companion
            x = start.x
            for row in rows:
                x = advance(x, row)
            check(not(x[i] & zeros or ~x[i] & ones), "wrong companion")
            count[low] += 1
            needs = tests(start, hv, x[i], low)
            check(not possible(start, h, companion, r6, *needs),
                  "possible lower partner " + record(history))
    return count
