"""Independent red substitutions, extending the forest strip calculation.

This module is called by openings.py with its verified forest and aperture
data. Each new child letter is computed here from ordinary joins.
"""

from collections import defaultdict
from functools import cache
from itertools import product

import chambers
import check as forest
import cycles
from red import F, FLAGS, failures, flags, frame, mixed_join, single
from tracks import (COLUMN, CUT, ID, J, L, P, RICH, SIX, TRI, W, X,
                    bridge, close, glue, indices, minima, multiply, offer,
                    pack, subset, unpack)


def reflected_word(w):
    pairs = []
    for j in range(0, len(w), 2):
        ends = [str((int(v) + 3) % 6) for v in w[j:j + 2]]
        pairs.append("".join(sorted(ends)))
    return "".join(sorted(pairs))


@cache
def reflected(m):
    return pack(reflected_word(w) for w in unpack(m))


def fixed():
    """Pure red joins, the two-station replacement and the mixed station."""
    d = pack(glue("ABCDEF", ("BCFEz", F), ("ADz", TRI)))
    v = pack(glue("ABCDEF", ("BCFjk", F), ("Agkh", X[0]), ("gDhEj", W)))
    assert reflected(d) == d
    for a in X:
        assert glue("ABCDE", ("CEkht", F), ("Agt", TRI),
                    ("glhj", a), ("lBjDk", W)) == W
        assert pack(glue("ABCDEF", ("BCFjk", F), ("Agkh", a), ("gDhEj", W))) == v
        for b in X:
            for y in (L, W):
                assert glue("ABCDE", ("CEtkh", F), ("Alhj", a), ("lmjnk", W),
                            ("mbnc", b), ("bBcDt", y)) == W
            assert glue("ABCDE", ("hiEkg", F), ("AbCdi", W),
                        ("bldh", a), ("lmgf", b), ("mBfDk", W)) == W
    return [(d, 2, True, True, 2), (v, 2, True, False, 2),
            (reflected(v), 2, False, True, 2)]


@cache
def panel_piece(i, both):
    """One or both sides of a blue edge carry a replaced red site."""
    tail = F if both else TRI
    middle = "AhkD" + ("Ez" if not both else "lm")
    last = "jzF" if not both else "lmjFE"
    return pack(glue("ABCDEF", ("BCjkh", F), (middle, (SIX[i],)), (last, tail)))


@cache
def panel(m, both):
    z = 0
    for i in indices(m):
        z |= panel_piece(i, both)
    return z


def candidates(rows, pure):
    # The unclosed pure profiles improve the raw pure words. Retain the
    # single J for the central sector of a double replacement.
    for (n, first, last, h), row in rows.items():
        if h or n == 1:
            for m in row:
                yield m, n, first, last, h
    for n, row in pure.items():
        for m in row:
            yield m, n, True, True, 0


def required(rows, pure):
    for m, n, first, last, h in candidates(rows, pure):
        if n >= 3 and h == 2:
            yield bridge(m), 2, False, False, 2
        for i in flags(first):
            a = multiply(COLUMN[i], m)
            if n >= 2:
                v = panel(a, False)
                yield v, 3, True, False, 2
                yield reflected(v), 3, False, True, 2
            for j in flags(last):
                yield panel(multiply(a, COLUMN[j]), True), 4, True, True, 2


def extend(m, key, letters):
    n, first, last, h = key
    for column in COLUMN:
        u = multiply(m, column)
        for v, cost, a, b, step in letters:
            if last and a and column == ID:
                continue
            yield multiply(u, v), (min(4, n + cost), first, b, min(2, h + step))


def closure(children, pure):
    """Alternate word saturation and generation of child letters."""
    core = [(J, 1, True, True, 0), (RICH, 1, False, False, 2)]
    core.extend((m, 2, False, False, 1) for m in children)
    core.extend(fixed())
    added, pending, rows = defaultdict(list), [], defaultdict(list)

    def insert(m, key):
        if offer(rows[key], m):
            pending.append((m, key))

    def current():
        return {(m, *key) for key, row in added.items() for m in row}

    letters = []
    fresh = core
    while fresh:
        for m, key in [(u, k) for k, row in rows.items() for u in row]:
            for step in extend(m, key, fresh):
                insert(*step)
        for m, *state in fresh:
            insert(m, tuple(state))
        old = current()
        letters = core + sorted(old)
        for m, key in pending:
            if m in rows[key]:
                for step in extend(m, key, letters):
                    insert(*step)
        pending.clear()
        for m, *state in required(rows, pure):
            offer(added[tuple(state)], m)
        fresh = sorted(current() - old)

    # Verify the final invariant without relying on discovery order.
    for m, *state in letters:
        assert any(subset(x, m) for x in rows[tuple(state)])
    transitions = 0
    for key, row in rows.items():
        for u in row:
            for v, new in extend(u, key, letters):
                assert any(subset(x, v) for x in rows[new])
                transitions += 1
    derived = 0
    for m, *state in required(rows, pure):
        assert any(subset(x, m) for x in added[tuple(state)])
        derived += 1
    counts = sorted(map(len, added.values()))
    size = sum(map(len, rows.values()))
    print("Extended prefixes", size, "derived letters", counts, "starts", len(letters),
          "extensions", transitions, "child tests", derived, flush=True)
    assert counts == [1, 5, 5, 26] and size == 949
    assert len(letters) == 271 and transitions == 510623
    return rows


@cache
def mixed_bottom(m, j):
    """Enter a BR replacement through the outside red chord."""
    return glue("ABCDE", ("ACstvw", unpack(m)), ("tBvk", X[j]), ("kwsED", F))


def rooted(rows, pure, labels, back, initial, permitted):
    for m, n, _, last, h in candidates(rows, pure):
        if h == 2 and n >= 4:
            assert close(m) == W
        if n >= 3 and h != 1:
            assert all(mixed_bottom(m, j) == W for j in flags(last))
    deficient = []
    for z in labels:
        for a, b in product(forest.SIDES, repeat=2):
            if not (a[0] or b[0]):
                continue
            u = forest.surround(a, z, b)
            for j in flags(b[0]):
                need = W - mixed_bottom(u, j)
                if need:
                    deficient.append((z, a, b, j, need))

    # The sole exceptional child is a continuation, never a starting label.
    assert len(deficient) == 1
    z, a, b, j, need = deficient[0]
    assert z == 2251799780129742 and z not in permitted and z not in initial
    assert (a, b, j, need) == ((2, 0), (0, 0), 0, {"34"})
    assert len(back[z]) == 2
    for context, v in back[z]:
        assert context == ((1, 0), (0, 0))
        inner = multiply(J, v)
        assert bridge(inner) == z
        # The three single omissions meet all five spokes of the red
        # site between the second outer station and the child.
        for second, child in ((CUT["C"], z), (J, bridge(multiply(CUT["B"], v))),
                              (J, bridge(inner, "left"))):
            m = multiply(multiply(multiply(J, P), second), child)
            assert "34" in mixed_bottom(m, 0)
    print("Mixed red chord: one deficit, two predecessors, three omissions each.",
          flush=True)


def red_aperture(rows, pure):
    left, right, new_left, new_right = set(), set(), set(), set()
    for m, n, first, last, h in candidates(rows, pure):
        if n < 2:
            continue
        for i, j in product(flags(first), FLAGS):
            u = frame(m, i, j)
            left.add(u)
            if h != 2:
                continue
            new_left.add(u)
            if n >= 3:
                assert all(mixed_join(u, k) == F for k in FLAGS)
                if not last or j:
                    assert single(u) == F
        for k in flags(last):
            v = multiply(m, COLUMN[k])
            right.add(v)
            if h == 2:
                new_right.add(v)
    tests = 0
    for aa, bb in ((new_left, right), (left, new_right)):
        a, b = minima(aa), minima(bb)
        assert next(failures(a, b), None) is None
        tests += len(a) * len(b)
    print("Red opening with an extended strip: paired tests", tests, flush=True)


def opposite(rows, pure):
    """The red aperture and a marked red site can face across a blue edge."""
    choices = minima(
        frame(m, i, j)
        for m, _, first, last, _ in candidates(rows, pure)
        for i, j in product(flags(first), flags(last))
    )
    assert len(choices) == 350
    # The other pentagon replaces the common red triangle and the last
    # ordinary station on either side. The shortened words may have weight 1.
    accept = {w: [0] * len(SIX) for w in F}
    for a, b in product(range(len(SIX)), repeat=2):
        for w in glue("ABCDE", ("pABqsr", (SIX[a],)), ("qtupED", (SIX[b],)),
                      ("srCut", F)):
            accept[w][a] |= 1 << b
    for row in accept.values():
        images = {cycles.partners(m, row) for m in choices}
        assert all(u & v for u in images for v in choices)
    print("Opposite red sites: paired tests", len(choices)**2, flush=True)


def blue_aperture(rows, pure, permitted):
    pool = minima(m for m, n, _, _, _ in candidates(rows, pure) if n >= 3)
    heavy = minima(m for m, n, _, _, h in candidates(rows, pure) if n >= 3 and h == 2)
    assert (len(pool), len(heavy)) == (379, 39)
    for leaves in product((L, W), repeat=3):
        for bits in product(FLAGS, repeat=4):
            if any(leaves[j] == leaves[j + 1] == L and not bits[j + 1] for j in range(2)):
                continue
            assert next(cycles.one(heavy, leaves, bits), None) is None

    for leaf in (L, W):
        for i, j, k in product(FLAGS, repeat=3):
            rows2 = cycles.second(cycles.tail2(leaf, X[j], X[k]))
            for a, b in ((heavy, pool), (pool, heavy)):
                first = {multiply(m, COLUMN[i]) for m in a}
                for row in rows2.values():
                    images = {cycles.partners(m, row) for m in first}
                    assert all(v & mask for v in b for mask in images)
    print("Blue opening: 39 extended minima against 379 strip minima.", flush=True)
    chambers.check(pool, permitted)


def check(children, pure, labels, initial, back, permitted):
    rows = closure(children, pure)
    rooted(rows, pure, labels, back, initial, permitted)
    red_aperture(rows, pure)
    opposite(rows, pure)
    blue_aperture(rows, pure, permitted)
    print("All independent red substitutions passed.", flush=True)
    return rows
