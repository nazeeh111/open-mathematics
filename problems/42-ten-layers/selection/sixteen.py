"""Test the six-layer selection problem [7,11] on sixteen inputs.

Use every puncture of the first matching and all allowed completions
of the second. The independent coverage check uses coloured traversals.
"""
from collections import Counter
from itertools import combinations
from pathlib import Path

import openings
from openings import check
from signals import play, column, indices
from joint import advance
from controls import as_rows, address, costs, scalar, projections

HERE = Path(__file__).resolve().parent
SHAPES = {
    192: ("C01", "C01", "C01", "C01"),
    193: ("C01", "C01", "C0101"),
    223: ("C0101", "C0101"),
}


def rows(key):
    x = openings.encode(16, key)
    return tuple(tuple(ord(c)-65 for c in x[j:j+16]) for j in (0, 16))


def names(a, b):
    """Read oriented first edges. Second edges are undirected."""
    unseen = set(range(len(a)))
    components = []

    def chain(start):
        x, word = start, ""
        while x in unseen:
            y = a[x]
            check(x != y, "raw vertex inside a chain")
            unseen.remove(x)
            unseen.remove(y)
            word += str(int(x > y))
            x = b[y]
        return word

    for x, y in enumerate(a):
        if x == y:
            unseen.remove(x)
            components.append("H" + chain(b[x]))
    for x, y in enumerate(b):
        if x == y and x in unseen:
            components.append("S" + openings.canonical(chain(x), False))
    while unseen:
        components.append("C" + openings.canonical(chain(min(unseen)), True))
    return tuple(sorted(components))


def complete(a, b):
    additions = []
    for i, j in combinations([x for x, y in enumerate(b) if x == y], 2):
        if a[i] == j:
            continue
        if (a[i] == i or a[j] == j or
                ((a[i] < i) != (a[j] < j)) or b[a[i]] == a[j]):
            additions.append((i, j))
    if not additions:
        return {names(a, b)}
    result = set()
    for i, j in additions:
        r = list(b)
        r[i], r[j] = j, i
        result.update(complete(a, r))
    return result


def strip(a, b, x):
    def delete(row):
        out = []
        for i, j in enumerate(row):
            if i != x:
                y = i if j == x else j
                out.append(y-int(y > x))
        return tuple(out)
    return delete(a), delete(b)


def schedule():
    for i, key in enumerate(sorted(openings.representatives(16))):
        check(names(*rows(key)) == key, "sixteen-wire names")
        yield f"16.{i}", 16, key, openings.encode(16, key)


def classify(survivors):
    good = {key for tag, n, key, _ in openings.cases() if n == 15 and tag in survivors}
    check(len(good) == 6, "fifteen-wire premise")
    bins = [Counter(), Counter()]
    yes = [{}, {}]
    for tag, _, key, _ in schedule():
        a, b = rows(key)
        for side in (0, 1):
            score = 0
            for x, y in enumerate(a):
                if int(x > y) == side:
                    score += complete(*strip(a, b, x)) <= good
            bins[side][score] += 1
            if score == 8:
                yes[side][int(tag.split(".")[1])] = key
    check(yes == [SHAPES, {}], "unexpected sixteen-wire opening")
    check(bins == [Counter({0: 314, 8: 3, 4: 3, 1: 1, 6: 1, 2: 1}),
                   Counter({0: 313, 1: 8, 2: 2})], "puncture histogram")
    # Delete the edge between maxima of the first four-cycle, and then pin a minimum.
    for i in (192, 193):
        a, b = rows(SHAPES[i])
        r = list(b)
        check(b[1] == 3, "edge between maxima")
        r[1], r[3] = 1, 3
        check(complete(*strip(a, r, 0)) - good, "expected a forbidden completion")
    return bins


def obstruction(index, start, group):
    """The first four-cycle is missing the edge between its two minima.

    The omitted signal is on the first wire, idle at step two.
    Order the other outputs as 5,...,16,2,3,4 (one-based).
    """
    a, b = rows(SHAPES[index])
    r = list(b)
    check(b[0] == 2, "edge between minima")
    r[0], r[2] = 0, 2
    order = list(range(4, 16)) + [1, 2, 3]
    tables = ({}, {})
    for word in range(1<<16):
        v = play(play(word, a), r)
        view = sum(((v >> i) & 1) << j for j, i in enumerate(order))
        tables[v & 1].setdefault(view, word)
    check(set(tables[1]) <= set(tables[0]) == set(start.words), "restricted image")
    words = sorted(v for v in tables[1] if v.bit_count() == 9)
    x = [column(words, i) for i in range(15)]
    all_words = (1<<len(words))-1
    result = []
    for h, *layers in group:
        snapshots = []
        y = x
        for row in layers:
            y = advance(y, row)
            snapshots.append(y)
        possible = y[h]
        for t, row in enumerate(layers):
            for i, j in enumerate(row):
                if i != j:
                    continue
                changed = snapshots[t].copy()
                changed[i] = all_words
                for step in layers[t+1:]:
                    changed = advance(changed, step)
                possible |= changed[h]
        check(possible != all_words, "no obstructing word")
        w = next(indices(all_words ^ possible))
        result.append(tables[1][words[w]])
    return result


def verify_inputs():
    for index, key in SHAPES.items():
        file = HERE/f"opening{index}.txt"
        layers = scalar.read_network(file, 16, 6)
        steps = as_rows(16, layers)
        check(address(steps[:2]) == openings.encode(16, key), "witness opening")
        check(steps[5][9] > 9 and costs(16, layers, 6, 10) == (7, 6), "witness ranks")
        column = projections.apply(layers, projections.masks(16))[9]
        truth = column.to_bytes(8192, "little")
        ones = [w for w in range(65536) if (truth[w//8] >> (w%8)) & 1]
        zeros = [w for w in range(65536) if not (truth[w//8] >> (w%8)) & 1]
        check(min(16-w.bit_count() for w in zeros) == 7 and
              min(w.bit_count() for w in ones) == 6, "parallel verification")
        print(f"16.{index} position 10 has costs 7 and 6 on 65536 inputs", flush=True)
