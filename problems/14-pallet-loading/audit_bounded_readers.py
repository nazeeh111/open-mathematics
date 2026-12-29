"""Checks for bounded-width readers and for checking a proposed reader.

The first test recovers just two cuts by search in the enlarged graph.
The actual bits after that use range counts and binary search. The second
test uses the emitted triples of a three-lane schedule. The last test
checks the candidate-circuit reduction directly by tile positions.
"""
from __future__ import annotations

from itertools import product
from random import Random

from audit_affine_projections import assignments, explicit, members, propagate, step
from audit_narrow_projections import extremes, layout
from narrow_projections import Narrow, TernaryClock


def thin_reader(rows):
    """Construct a mask of slots with bottom exactly at the sample."""
    if not all(rows):
        e = rows.index(0)
        return rows[:e] + (0,) * (len(rows) - e)

    # Find the cuts. In the theorem these indices are nonuniform advice.
    ends = [extremes(row) for row in rows]
    labels = [0] * len(rows)
    stack = [(0, 1 << x) for x in members(rows[0])]
    while stack:
        j, u = stack.pop()
        if labels[j] & u:
            continue
        labels[j] |= u
        if j == len(rows) - 1:
            return None
        stack.extend((j + 1, 1 << x) for x in members(step(u, rows[j+1])))
        if j > 0:
            for side in (0, 1):
                if u == ends[j][side]:
                    stack.append((j - 1, ends[j-1][side]))
    cuts = [max(j for j, m in enumerate(labels) if m & ends[j][side])
            for side in (0, 1)]
    one = [rows[0]]
    middle = [0]
    for j in range(1, len(rows)):
        left, right = ends[j]
        assert left != right or ((j <= cuts[0]) == (j <= cuts[1]))
        one.append((left if j <= cuts[0] else 0) | (right if j <= cuts[1] else 0))
        middle.append(rows[j] & ~(left | right) if j+1 < len(rows) else 0)
        assert middle[-1].bit_count() <= 1

    # Explicit prefix sums stand in for the compressed pair counts.
    # bad[j]-bad[s] counts broken steps from layer s to layer j.
    bad, entry = [0], [0]
    for j in range(1, len(rows)):
        bad.append(bad[-1] + int(not step(middle[j-1], middle[j])))
        entry.append(entry[-1] + bool(step(one[j-1], middle[j])))

    result = one.copy()
    for j in range(1, len(rows)):
        if not middle[j]:
            continue
        lo, hi = 1, j
        while lo < hi:
            m = (lo + hi) // 2
            if bad[j] == bad[m]:
                hi = m
            else:
                lo = m + 1
        if entry[j] > entry[lo-1]:
            result[j] |= middle[j]
    return tuple(result)


def test_thin():
    cases = feasible = interior = 0

    def one(rows):
        nonlocal cases, feasible, interior
        answer = thin_reader(rows)
        assert (answer is None) == bool(propagate(rows))
        cases += 1
        if answer is not None:
            feasible += 1
            assert answer[0] == rows[0] and answer[-1] == 0
            for j, mask in enumerate(answer):
                assert not mask & ~rows[j]
                if j:
                    assert not step(answer[j-1], rows[j]) & ~mask
                if 0 < j < len(rows)-1 and rows[j].bit_count() == 3:
                    interior += 1

    for width in range(2, 8):
        masks = [m for m in range(1 << (width-1)) if not m & (m << 1)]
        for n in range(2, 5 if width < 7 else 4):
            for rows in product(masks, repeat=n):
                one(rows)
    print("reader with cuts: inputs, feasible, interior queries", cases, feasible, interior)

    rows = (2,) + (21,) * 127 + (16,)
    one(rows)
    assert all(m & 4 for m in thin_reader(rows)[1:-1])
    print("reader with cuts: 127 successive unlabelled layers")


def query_schedule(r, w, clauses, prime_only):
    """Free bits first, witness bits after them, in one-based literals."""
    if r < 1 or w < 0 or any(not 1 <= len(c) <= 3 for c in clauses):
        raise ValueError("need free bits and nonempty clauses of length at most three")
    clock = TernaryClock(r+1+w, len(clauses))
    p = Narrow(0, 2, clock, prime_only)
    first = clock.boundary(0, False)
    p.clear(1, first)
    p.clear(2, first)
    chosen = list(clock.valid)
    for i, c in enumerate(clauses):
        for k in range(3):
            v = c[min(k, len(c)-1)]
            assert 1 <= abs(v) <= r+w
            bit = abs(v)-1 + (abs(v) > r)
            chosen.append((clock.value(r+1+w+i, k, False),
                           clock.value(bit, int(v > 0))))
    p.copy(0, 1, tuple(chosen) + ((clock.value(r, 0),),))
    offset = len(p.rows)-1
    p.clear(1, tuple(chosen) + ((clock.value(r, 1),),))
    end = clock.boundary(r, True)
    p.copy(1, 2, end)
    p.clear(1, end)
    p.clear(0, clock.boundary(0, True))
    p.pad()
    layout(p)
    probes = {clock.time(bits + (0,) + (1,)*w + (2,)*len(clauses))
              * len(p.rows) + offset: bits for bits in assignments(r)}
    return p, probes


def inspect_queries(p, probes, rows, expected):
    """Propagate both ways, including from the unreachable probes to the top."""
    seen = []
    for reverse in (False, True):
        answers = {}
        active = -1
        for j, row in rows(reverse):
            active = step(active, row)
            if j in probes:
                assert row == p.base
                answers[probes[j]] = bool(active & (1 << p.x(1))) ^ reverse
        assert not active
        assert answers == expected, (answers, expected)
        seen.append(answers)
    assert seen[0] == seen[1]


def selected_segments(p, records):
    """Recover full segments from triples, skipping most invalid times."""
    D = len(p.rows)
    times = {p.clock.time(z) for z in product(*(range(k) for k in p.clock.limits))}
    times.update((1, 2, p.clock.size-1))
    index = {}
    for x, res, period in records:
        q, rem = divmod(period, D)
        assert rem == 0 and 0 <= res < period and p.layers % period == 0
        residue, h = divmod(res, D)
        index.setdefault(q, {}).setdefault(residue, []).append((h, 1 << x))

    def rows(reverse):
        for t in sorted(times, reverse=reverse):
            segment = [0] * D
            for q, group in index.items():
                for h, x in group.get(t % q, ()):
                    assert not step(x, segment[h])
                    segment[h] |= x
            assert all(m == r.mask(t) for m, r in zip(segment, p.rows))
            for h in (reversed(range(D)) if reverse else range(D)):
                yield D*t+h, segment[h]

    return rows, len(times)*D


def test_queries():
    schedules = queries = triples = layers = 0
    for mode in (False, True):
        p, probes = query_schedule(1, 0, ((1,),), mode)
        data = list(p.records())
        board = explicit(p.width, p.layers, data)
        assert board is not None

        def rows(reverse):
            for j in (reversed(range(len(board))) if reverse else range(len(board))):
                yield j, board[j]

        inspect_queries(p, probes, rows, {(0,): False, (1,): True})
        schedules += 1
        queries += len(probes)
        triples += len(data)
        layers += p.layers
    print("three lanes, full expansion: schedules, probes, records, layers",
          schedules, queries, triples, layers)

    rng = Random(51339)
    schedules = queries = triples = layers = positive = 0
    formulas = [(2, 1, ((1, 3), (2, -3))), (1, 1, ((1,), (-1,))),
                (2, 2, ((1, -3), (2, -4), (3, 4)))]
    for _ in range(5):
        r, w = 2, 1
        cnf = tuple(tuple(rng.choice((-1, 1)) * rng.randint(1, r+w)
                          for _ in range(rng.randint(1, 3))) for _ in range(2))
        formulas.append((r, w, cnf))
    for r, w, clauses in formulas:
        def sat(bits):
            return any(all(any((bits + v)[abs(lit)-1] == (lit > 0) for lit in c)
                           for c in clauses) for v in assignments(w))

        expected = {bits: sat(bits) for bits in assignments(r)}
        for mode in (False, True):
            p, probes = query_schedule(r, w, clauses, mode)
            data = list(p.records())
            rows, size = selected_segments(p, data)
            inspect_queries(p, probes, rows, expected)
            schedules += 1
            queries += len(probes)
            triples += len(data)
            layers += size
            positive += sum(expected.values())
    print("three lanes, sampled: schedules, probes, true, records, sampled layers",
          schedules, queries, positive, triples, layers)


def test_checking():
    tests = valid = 0
    for n in range(1, 4):
        jmax = 1 << (n+1)
        records = [(0, (1 << i)-1, 1 << (i+1)) for i in range(n+1)]
        assert explicit(2, jmax, records) == [1]*(jmax-1) + [0]
        for table in range(1 << (1 << n)):
            ys = [3*j - (not (table >> (j % (1 << n)) & 1))
                  for j in range(jmax-1)]
            fits = (ys[0] >= 0 and ys[-1]+3 <= 3*jmax-1 and
                    all(x+3 <= y for x, y in zip(ys, ys[1:])))
            assert fits == (table == (1 << (1 << n))-1)
            tests += 1
            valid += fits
    print("checking a reader: truth tables, valid", tests, valid)


if __name__ == "__main__":
    test_thin()
    test_queries()
    test_checking()
    print("All checks passed.")
