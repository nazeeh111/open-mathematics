"""Finite checks for affine_projections.py. Run python3 -B audit_affine_projections.py.

The geometry oracle enumerates all wall-compatible vertical offsets independently
of the path test. Small demonstrations expand actual record triples. Larger
checks evaluate the guarded rows only at relevant times, as reported.
"""
from __future__ import annotations

from itertools import product
from math import isqrt, lcm
from random import Random
from typing import Iterable

from affine_projections import (Clock, Formula, Nested, Program, Record, legal,
                                nested_complete, probe_slot, query_program,
                                reduce_formula)

RNG = Random(73_551_904)


def assignments(bits: int):
    return product((0, 1), repeat=bits)


def members(bits: int):
    while bits:
        b = bits & -bits
        yield b.bit_length() - 1
        bits ^= b


def step(reached: int, row: int) -> int:
    return row & (reached | reached << 1 | reached >> 1)


def propagate(rows: Iterable[int], initial: int = -1) -> int:
    for row in rows:
        initial = step(initial, row)
    return initial


def placements(rows: tuple[int, ...]):
    """Exhaustive choices of bottom positions. No graph criterion is used."""
    height = 3 * len(rows) - 1
    slots = [(x, j) for j, mask in enumerate(rows) for x in members(mask)]
    choices = [range(max(0, 3 * j - 2), min(3 * j, height - 3) + 1)
               for _, j in slots]
    close = [(i, k) for i in range(len(slots)) for k in range(i)
             if abs(slots[i][0] - slots[k][0]) < 2]
    for ys in product(*choices):
        if all(abs(ys[i] - ys[k]) >= 3 for i, k in close):
            yield ys


def audit_geometry():
    total = success = placements_checked = 0
    for width in range(2, 7):
        choices = [m for m in range(1 << (width - 1)) if not m & (m << 1)]
        for layers in range(2, 5):
            for rows in product(choices, repeat=layers):
                total += 1
                forward = []
                mask = -1
                for j, row in enumerate(rows):
                    mask = step(mask, row)
                    forward.append(mask)
                canonical = tuple(3 * j - int(not ((forward[j] >> x) & 1))
                                  for j, row in enumerate(rows) for x in members(row))
                actual = list(placements(rows))
                placements_checked += len(actual)
                assert (not mask) == bool(actual), (width, rows)
                if actual:
                    assert canonical in actual
                    success += 1
    print("geometry: boards, feasible, legal placements", total, success,
          placements_checked)


def audit_fractional():
    """Direct half-unit positions. Verify forced bits and integral rounding."""
    cases = feasible = placements_seen = fractional = 0
    for width in range(2, 6):
        masks = tuple(m for m in range(1 << (width-1)) if not m & (m << 1))
        for length in (2, 3):
            for rows in product(masks, repeat=length):
                cases += 1
                slots = [(j, x) for j, row in enumerate(rows) for x in members(row)]
                close = [(i, k) for i, (_, x) in enumerate(slots)
                         for k, (_, y) in enumerate(slots[:i]) if abs(x-y) < 2]
                choices = [range(max(0, 6*j-4), min(6*j, 6*length-8)+1)
                           for j, x in slots]
                low = [propagate(rows[:j+1]) for j in range(length)]
                high = [propagate(reversed(rows[j:])) for j in range(length)]
                ok = False
                for bottoms in product(*choices):
                    if any(abs(bottoms[i]-bottoms[k]) < 6 for i, k in close):
                        continue
                    placements_seen += 1
                    fractional += any(y % 2 for y in bottoms)
                    ok = True
                    rounded = []
                    for (j, x), y in zip(slots, bottoms):
                        if low[j] & (1 << x):
                            assert y == 6*j
                        if high[j] & (1 << x):
                            assert y <= 6*j-2
                        v = 3*j - (y != 6*j)
                        assert 0 <= v <= 3*length-4
                        assert v <= 3*j <= v+2
                        rounded.append(v)
                    assert all(abs(rounded[i] - rounded[k]) >= 3 for i, k in close)
                assert ok == (low[-1] == 0)
                feasible += ok
    print("half-unit check: inputs, feasible, placements, fractional",
          cases, feasible, placements_seen, fractional)


def explicit(width: int, layers: int, records: list[Record]) -> list[int] | None:
    """Expand only the recorded APs and reject duplicate/overlapping slots."""
    if width < 2 or layers < 2:
        return None
    rows = [0] * layers
    for x, r, d in records:
        if not (0 <= x <= width - 2 and 0 <= r < d):
            return None
        bit = 1 << x
        near = bit | bit << 1 | bit >> 1
        for j in range(r, layers, d):
            if rows[j] & near:
                return None
            rows[j] |= bit
    return rows


def audit_records():
    checks = 0
    for d in range(1, 10):
        for e in range(1, 10):
            for r, s in product(range(d), range(e)):
                for y in range(4):
                    for length in (2, 7, 17, 40, lcm(d, e) + 2):
                        data = [(1, r, d), (y, s, e)]
                        assert legal(5, length, data) == (
                            explicit(5, length, data) is not None)
                        checks += 1
    assert not legal(4, 5, [(3, 0, 1)])
    assert not legal(4, 5, [(1, 0, 0)])
    assert not legal(4, 5, [(1, 1, 1)])
    assert not legal(4, 5, [(1, -1, 7)])
    print("record collisions: pairs, malformed inputs", checks, 4)


def audit_nested():
    total = yes = reads = 0
    for _ in range(600):
        width = RNG.randint(3, 15)
        layers = RNG.randint(2, 120)
        periods = [1]
        for _ in range(RNG.randrange(6)):
            periods.append(periods[-1] * RNG.randint(2, 4))
        records = []
        for _ in range(RNG.randint(0, 25)):
            d = RNG.choice(periods)
            item = (RNG.randrange(width - 1), RNG.randrange(d), d)
            if explicit(width, layers, records + [item]) is not None:
                records.append(item)
        rows = explicit(width, layers, records)
        assert rows is not None
        solver = Nested(width, layers, records)
        assert solver.feasible() == (propagate(rows) == 0)
        total += 1
        if solver.feasible():
            yes += 1
            mask = -1
            for j, row in enumerate(rows):
                mask = step(mask, row)
                if row and (j < 3 or j >= layers - 3 or RNG.randrange(12) == 0):
                    for x in members(row):
                        assert solver.bottom(j, x) == 3 * j - int(not mask & (1 << x))
                        reads += 1
    # Consecutive alternating starts give an obstruction through the full
    # height. Removing a single sampled slot can permit completion.
    huge = 2**257
    chain = [(0, 0, 2), (1, 1, 2)]
    assert not Nested(3, huge, chain).feasible()
    single_missing = [(0, 0, 2)] + [(1, 2**i - 1, 2**(i+1)) for i in range(1, 257)]
    yes_case = Nested(3, huge + 1, single_missing)
    assert yes_case.feasible()
    assert yes_case.bottom(huge - 2, 0) == 3 * (huge - 2)
    assert yes_case.bottom(huge, 0) == 3 * huge - 1
    assert not Nested(3, huge - 1, single_missing).feasible()
    try:
        Nested(4, 10, [(0, 0, 2), (2, 0, 3)])
    except ValueError:
        pass
    else:
        raise AssertionError("bad chain accepted")
    assert nested_complete(4, 12, [(0, 0, 2), (2, 0, 3)])
    assert not nested_complete(3, 12, [(0, 0, 2), (1, 0, 3)])
    assert not nested_complete(4, 12, [(0, 0, 2), (2, 0, 3), (2, 1, 3),
                                       (2, 2, 3)])
    print("nested: boards, feasible, sampled bottoms, huge heights", total, yes, reads, 3)


def truth(formula: Formula, params: tuple[int, ...] = ()) -> bool:
    """Evaluate quantifiers recursively, independently of the traversal."""
    assert len(params) == formula.parameters

    def rec(bits):
        if len(bits) == len(formula.prefix):
            word = bits + params
            return all(any(word[abs(lit) - 1] == (lit > 0) for lit in clause)
                       for clause in formula.clauses)
        combine = all if formula.prefix[len(bits)] == "A" else any
        return combine(rec(bits + (v,)) for v in (0, 1))
    return rec(())


def table_clauses(bits: int, table: int):
    """One forbidden-assignment clause for each zero of a truth table."""
    return tuple(tuple((i + 1) * (1 - 2 * v) for i, v in enumerate(word))
                 for k, word in enumerate(assignments(bits)) if not table >> k & 1)


def audit_clock():
    exhaustive = orders = 0
    for bits in range(1, 15):
        clock = Clock(bits)
        times = [clock.time(word) for word in assignments(bits)]
        assert times == sorted(set(times)) and times[-1] < clock.size
        orders += len(times)
        if bits <= 4:
            available = [t for t in range(clock.size)
                         if all(any(t % m in residues for m, residues in clause)
                                for clause in clock.valid)]
            assert times == available
            exhaustive += clock.size
    print("clock: ordered words, exhaustive times", orders, exhaustive)


def audit_gadgets():
    cases = 0
    clock = Clock(1)
    guard = (((2, (1,)),), ((3, (1,)), (5, (3,))))
    for radius in (0, 1, 2):
        for i in range(-radius, radius + 1):
            for j in (i - 1, i, i + 1):
                if abs(j) > radius:
                    continue
                prog = Program(radius, clock)
                if i == j:
                    prog.clear(i, guard)
                else:
                    prog.copy(i, j, guard)
                for t in range(30):
                    expected = t % 2 == 1 and (t % 3 == 1 or t % 5 == 3)
                    rows = [row.mask(t) for row in prog.rows]
                    assert all(m < 1 << (prog.width - 1) and not m & (m << 1)
                               for m in rows)
                    for start in assignments(2 * radius + 1):
                        active = sum(bit << prog.x(k - radius)
                                     for k, bit in enumerate(start))
                        want = active
                        if expected:
                            if i == j:
                                want &= ~(1 << prog.x(i))
                            else:
                                want |= start[i + radius] << prog.x(j)
                        assert propagate(rows, active) == want
                        cases += 1
    print("primitive operations: guarded cases", cases)


def schedule_shape(prog: Program):
    d = len(prog.rows)
    assert d > prog.clock.groups[-1][-1]
    assert all(d % p for p in range(2, isqrt(d) + 1))
    primes = {v for group in prog.clock.groups for v in group}
    assert prog.rows[0].base == prog.rows[-1].base == prog.centres
    for row in prog.rows:
        assert not row.base & row.extra
        assert row.extra.bit_count() <= 1
        possible = row.base | row.extra
        assert possible < 1 << (prog.width - 1)
        assert not possible & (possible << 1)
        p, residues = row.test
        assert p == 1 or p in primes
        assert len(set(residues)) == len(residues)
        assert all(0 <= v < p for v in residues)


def expanded(prog: Program):
    """Expand the actual output triples, independent of .mask()."""
    schedule_shape(prog)
    data = list(prog.records())
    assert all(prog.layers % d == 0 for _, _, d in data)
    rows = explicit(prog.width, prog.layers, data)
    assert rows is not None
    assert all(rows[j] == row.mask(t) for t in range(prog.clock.size)
               for j, row in enumerate(prog.rows, t * len(prog.rows)))
    return rows, len(data)


def symbolic(prog: Program):
    """Use all valid times. For large clocks this skips inactive times."""
    schedule_shape(prog)
    times = [prog.clock.time(word) for word in assignments(len(prog.clock.weights))]
    assert times == sorted(set(times))
    active = prog.centres
    for t in times:
        active = propagate((r.mask(t) for r in prog.rows), active)
    # Check a non-event as the identity on each one-lane input.
    t = min(prog.clock.size - 1, 1)
    if t not in times:
        for x in members(prog.centres):
            assert propagate((row.mask(t) for row in prog.rows), 1 << x) == 1 << x
    return bool(active)


def audit_formulas():
    explicit_cases = explicit_yes = explicit_rows = triples = 0
    larger = larger_true = 0

    def full(q):
        nonlocal explicit_cases, explicit_yes, explicit_rows, triples
        p = reduce_formula(q)
        rows, count = expanded(p)
        assert bool(propagate(rows)) == truth(q), q
        explicit_cases += 1
        explicit_yes += not truth(q)
        explicit_rows += len(rows)
        triples += count

    for n in (1, 2, 3):
        for quant in product("AE", repeat=n):
            for table in range(1 << (1 << n)):
                q = Formula("".join(quant), table_clauses(n, table))
                if n < 3:
                    full(q)
                else:
                    assert symbolic(reduce_formula(q)) == truth(q), q
                    larger += 1
                    larger_true += truth(q)
    full(Formula("EAE", ((1, -2), (2, 3), (-1, -3))))
    full(Formula("AEA", ((-1, 2, -3), (1, -2), (-2,))))
    full(Formula("AA", ((),)))
    full(Formula("EA", ((1, -1), (2, 2, -2))))
    print("QBF complete record expansion: formulas, feasible, rows, triples",
          explicit_cases, explicit_yes, explicit_rows, triples)
    print("three-bit truth tables: formulas at valid times, true", larger, larger_true)
    random_count = random_true = 0
    for n in range(4, 9):
        for _ in range(24):
            prefix = "".join(RNG.choice("AE") for _ in range(n))
            clauses = tuple(tuple(RNG.choice((-1, 1)) * RNG.randint(1, n)
                                   for _ in range(RNG.randint(1, 3)))
                            for _ in range(RNG.randint(1, 9)))
            q = Formula(prefix, clauses)
            assert symbolic(reduce_formula(q)) == truth(q), q
            random_count += 1
            random_true += truth(q)
    print("longer QBFs at valid times: formulas, true", random_count, random_true)


def mark_probes(p: Program, params: int, *, full: bool):
    requested = {probe_slot(p, bits)[0]: bits for bits in assignments(params)}
    x = p.x(0)
    if full:
        rows, _ = expanded(p)
        def visits(reverse=False):
            indices = range(len(rows) - 1, -1, -1) if reverse else range(len(rows))
            return ((j, rows[j]) for j in indices)
    else:
        times = [p.clock.time(word) for word in assignments(len(p.clock.weights))]
        def visits(reverse=False):
            indices = range(len(p.rows) - 1, -1, -1) if reverse else range(len(p.rows))
            return ((t * len(p.rows) + i, p.rows[i].mask(t))
                    for t in (reversed(times) if reverse else times) for i in indices)
    forward, backward = {}, {}
    active = -1
    for j, row in visits():
        active = step(active, row)
        if j in requested:
            assert row & (1 << x)
            forward[requested[j]] = bool(active & (1 << x))
    if active:
        return None
    active = -1
    for j, row in visits(True):
        active = step(active, row)
        if j in requested:
            backward[requested[j]] = bool(active & (1 << x))
    return forward, backward


def audit_probes():
    # A free input z and one quantified auxiliary. The two formulas
    # are complements. Replay all triples including invalid times.
    yes = Formula("E", ((1,), (-1, 2)), 1)
    no = Formula("A", ((1, -2),), 1)
    p = query_program(yes, no)
    for bad in ((), (0, 0), (2,)):
        try:
            probe_slot(p, bad)
        except ValueError:
            pass
        else:
            raise AssertionError(("malformed parameter string accepted", bad))
    for bits, slot in (((0,), (33398, 18)), ((1,), (1288883, 18))):
        assert probe_slot(p, bits) == slot
    print("probe validation: three malformed strings rejected, two exact coordinates")
    marks = mark_probes(p, 1, full=True)
    assert marks == ({(0,): False, (1,): True}, {(0,): True, (1,): False})
    assert mark_probes(query_program(yes, yes), 1, full=False) is None
    print("probe full expansion: layers, records, forced values",
          p.layers, len(list(p.records())), len(marks[0]))
    total = queries = 0
    for prefix in ("AE", "EA", "EE", "AA", "AEA", "EAE"):
        n = len(prefix)
        for table in range(16):
            prefix2 = prefix.translate(str.maketrans("AE", "EA"))
            positive = tuple(tuple((abs(v) + n) * (1 if v > 0 else -1) for v in c)
                             for c in table_clauses(2, table))
            negative = tuple(tuple((abs(v) + n) * (1 if v > 0 else -1) for v in c)
                             for c in table_clauses(2, 15 ^ table))
            f = Formula(prefix, positive + ((-1, 1),), 2)
            g = Formula(prefix2, negative + ((1, -1),), 2)
            forward, backward = mark_probes(query_program(f, g), 2, full=False)
            for bits in assignments(2):
                assert forward[bits] == truth(f, bits) == (not backward[bits])
                queries += 1
            total += 1
    print("two-parameter valid-time probes: schedules, forced values", total, queries)


if __name__ == "__main__":
    audit_geometry()
    audit_fractional()
    audit_records()
    audit_nested()
    audit_clock()
    audit_gadgets()
    audit_formulas()
    audit_probes()
    print("All checks passed.")
