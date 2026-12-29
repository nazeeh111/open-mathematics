"""Replay both width-tight reductions and the proof by backward extreme edges."""
from functools import lru_cache
from itertools import product
from math import isqrt
from random import Random

from affine_projections import Formula
from narrow_projections import Narrow, TernaryClock, reduce_bounded
from audit_affine_projections import explicit, members, propagate, truth

RNG = Random(931425)


def extremes(mask):
    return (mask & -mask, 1 << (mask.bit_length() - 1))


def augmented(rows):
    """Actual graph search after adding both reverse boundary edges."""
    if not all(rows):
        return False
    seen = set()
    todo = [(0, i) for i in members(rows[0])]
    while todo:
        j, x = todo.pop()
        if (j, x) in seen:
            continue
        seen.add((j, x))
        if j == len(rows) - 1:
            return True
        for y in members(rows[j + 1]):
            if abs(x-y) <= 1:
                todo.append((j + 1, y))
        if j:
            for k, b in enumerate(extremes(rows[j])):
                if (1 << x) == b:
                    todo.append((j - 1, extremes(rows[j-1])[k].bit_length() - 1))
    return False


@lru_cache(maxsize=65536)
def missing(rows):
    if not all(rows):
        return True
    if len(rows) <= 1:
        return False
    if max(m.bit_count() for m in rows) <= 1:
        return any(abs(a.bit_length() - b.bit_length()) > 1
                   for a, b in zip(rows, rows[1:]))
    n = len(rows)
    edge = [extremes(row) for row in rows]
    trim = [m & ~(lo | hi) for m, (lo, hi) in zip(rows, edge)]
    for left_cut in range(n-1):
        for right_cut in range(n-1):
            if any(lo == hi and (i <= left_cut) != (i <= right_cut)
                   for i, (lo, hi) in enumerate(edge)):
                continue
            inside, outside = [(0, 1 << v) for v in members(rows[0])], []
            for i in range(1, n-1):
                for cut, point in zip((left_cut, right_cut), edge[i]):
                    (inside if i <= cut else outside).append((i, point))
            outside.extend((n-1, 1 << v) for v in members(rows[-1]))
            if all(missing((u, *trim[i+1:j], v))
                   for i, u in inside for j, v in outside if i < j):
                return True
    return False


def check_extremes():
    cases = success = 0

    def one(rows):
        nonlocal cases, success
        full = bool(propagate(rows))
        assert augmented(rows) == full, rows
        assert missing(rows) != full, rows
        cases += 1
        success += full

    for width in range(2, 9):
        masks = [m for m in range(1, 1 << (width-1)) if not m & (m << 1)]
        for length in range(1, 5 if width < 7 else 4):
            for rows in product(masks, repeat=length):
                one(rows)
    print("extreme edges, exhaustive nonempty layers: instances, paths", cases, success)
    cases = success = 0
    for width in range(4, 14):
        masks = [m for m in range(1, 1 << (width-1)) if not m & (m << 1)]
        for _ in range(150):
            one(tuple(RNG.choice(masks) for _ in range(RNG.randint(3, 9))))
    print("extreme edges, random nonempty layers: instances, paths", cases, success)
    # Dropping order invalidates the reverse-edge rule. A path reaching
    # the left at layer two can walk backward to an unreachable left
    # vertex in layer one and continue on the right.
    first, second, third = {1}, {(0, 1), (1, 0)}, {1}
    before = {v for u, v in second if u in first}
    assert not before & third and 0 in before and (0, 1) in second


def check_clock():
    tested = valid = 0
    for n, c in ((1, 1), (1, 2), (2, 1)):
        clock = TernaryClock(n, c)
        times = [clock.time(z) for z in product(*(range(m) for m in clock.limits))]
        exact = [t for t in range(clock.size)
                 if all(any(t % p in good for p, good in clause)
                        for clause in clock.valid)]
        assert times == exact
        tested += clock.size
        valid += len(times)
    print("ternary clock: full times, accepted", tested, valid)


def layout(prog):
    W, cap = prog.width, len(prog.lanes) + 1
    assert W == 2*cap + prog.space - 2
    D = len(prog.rows)
    assert all(D % d for d in range(2, isqrt(D)+1))
    assert D > prog.clock.groups[-1][-1]
    primes = set(p for g in prog.clock.groups for p in g)
    allowed = {1} | primes
    if prog.space == 2:
        allowed |= {p*q for p in primes for q in primes if p != q}
    for row in prog.rows:
        p, res = row.test
        assert p in allowed and len(set(res)) == len(res)
        assert all(0 <= v < p for v in res)
        assert not row.fixed & (row.yes | row.no)
        for choice in (row.yes, row.no):
            mask = row.fixed | choice
            assert mask < 1 << (W-1)
            assert not mask & (mask << 1)
            assert mask.bit_count() <= cap


def check_operations():
    cases = 0
    guard = (((2, (1,)),), ((3, (1,)), (5, (3,))))
    for n in range(1, 6):
        for mode in (False, True):
            for x in range(n):
                for y in (x-1, x, x+1):
                    if not 0 <= y < n:
                        continue
                    prog = Narrow(0, n-1, TernaryClock(1, 0), mode)
                    if x == y:
                        prog.clear(x, guard)
                    else:
                        prog.copy(x, y, guard)
                    assert prog.rows[-1].fixed == prog.base
                    for t in range(30):
                        holds = t % 2 == 1 and (t % 3 == 1 or t % 5 == 3)
                        rows = [r.mask(t) for r in prog.rows]
                        assert all((not m & (m << 1)) and m.bit_count() <= n+1
                                   and m < 1 << (prog.width-1) for m in rows)
                        for flags in product((0, 1), repeat=n):
                            start = sum(b << (2*i) for i, b in enumerate(flags))
                            end = start
                            if holds:
                                if x == y:
                                    end &= ~(1 << (2*y))
                                else:
                                    end |= flags[x] << (2*y)
                            assert propagate(rows, start) == end, (n, t, x, y, mode, flags)
                            cases += 1
    print("compact operations: input sets and guard outcomes", cases)


def replay(prog):
    """Parallel path search at valid times, using disjoint fields of one integer.

    An unused high bit separates fields. This computes the transition from
    EACH individual lane at each valid time before composing in time order.
    """
    layout(prog)
    W = prog.width
    times = [prog.clock.time(z)
             for z in product(*(range(m) for m in prog.clock.limits))]
    assert sorted(set(times)) == times
    extra = [t for t in (1, 2, prog.clock.size - 1) if t not in times]
    joined = times + extra
    rep = sum(1 << (i * W) for i in range(len(joined)))
    states = {x: rep << x for x in members(prog.base)}
    masks = {}
    for row in prog.rows:
        if row.test not in masks:
            p, allowed = row.test
            masks[row.test] = sum(1 << (i*W) for i, t in enumerate(joined)
                                   if t % p in allowed)
        selected = masks[row.test]
        available = row.fixed * rep | row.yes * selected | row.no * (rep ^ selected)
        for x, r in states.items():
            states[x] = (r | r << 1 | r >> 1) & available

    active = prog.base
    for i in range(len(times)):
        current = 0
        for x in members(active):
            current |= (states[x] >> (i * W)) & prog.base
        active = current
    for i in range(len(times), len(joined)):
        for x in states:
            assert (states[x] >> (i * W)) & prog.base == 1 << x
    return bool(active)


def reference(q):
    # If the prefix ends universally, the matrix denotes the negated CNF.
    if q.prefix.endswith("E"):
        return truth(q)
    dual = q.prefix.translate(str.maketrans("AE", "EA"))
    return not truth(Formula(dual, q.clauses))


def audit_formulas():
    full_count = nrows = nrecords = yes = 0
    for q in (Formula("A", ((1,),)), Formula("A", ((1,), (-1,))),
              Formula("AE", ((-1, 2),))):
        for mode in (False, True):
            prog = reduce_bounded(q, mode)
            records = list(prog.records())
            rows = explicit(prog.width, prog.layers, records)
            assert rows is not None
            assert all(prog.layers % d == 0 for _, _, d in records)
            assert bool(propagate(rows)) == replay(prog) == reference(q)
            full_count += 1
            yes += not reference(q)
            nrows += len(rows)
            nrecords += len(records)
    print("compact full expansion: formulas, feasible, layers, records",
          full_count, yes, nrows, nrecords)
    count = truth_count = 0
    for n in range(1, 7):
        for prefix in ("AEAEAE"[:n], "AAEEAA"[:n]):
            for _ in range(4):
                clauses = tuple(tuple(RNG.choice((-1, 1)) * RNG.randint(1, n)
                                       for _ in range(RNG.randint(1, 3)))
                                for _ in range(2))
                q = Formula(prefix, clauses)
                expected = reference(q)
                for mode in (False, True):
                    prog = reduce_bounded(q, mode)
                    assert replay(prog) == expected, (q, mode)
                    count += 1
                    truth_count += expected
    print("compact valid times: formulas through six blocks, true", count, truth_count)


if __name__ == "__main__":
    check_extremes()
    check_clock()
    check_operations()
    audit_formulas()
    print("All checks passed.")
