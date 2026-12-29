"""Compact reduction for the exact fixed-width hierarchy.

Use reduce_bounded(Formula(...), prime_only=False) for width 2*K or
prime_only=True for periods D or D*p at width 2*K+2. K is one more than
the number of maximal quantifier blocks. Prefixes start with A. The
matrix is the given CNF if the last block is existential and the
NEGATION of the given CNF if it is universal. A full path means true.
"""
from __future__ import annotations

from dataclasses import dataclass
from math import lcm, prod
from typing import Iterator

from affine_projections import Formula, Guard, Record, Test, _primes


def _positions(mask: int):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


class TernaryClock:
    """Assignments include Boolean bits followed by ternary selectors."""
    def __init__(self, bits: int, selectors: int):
        self.limits = (2,) * bits + (3,) * selectors
        stream = _primes()
        next(stream)  # start at 3, so the ternary residues are distinct
        groups = []
        previous = 1
        for _ in self.limits:
            g = []
            value = 1
            while value < 3 * previous:
                p = next(stream)
                g.append(p)
                value *= p
            groups.append(g)
            previous = value
        self.groups = groups
        self.size = prod(prod(g) for g in groups)
        self.weights = tuple(self.size // prod(g) for g in groups)
        checks = []
        for i, group in enumerate(groups):
            for p in group:
                checks.append(((p, tuple(self.weights[i] * v % p
                                         for v in range(self.limits[i]))),))
            for p in group[1:]:
                for v in range(self.limits[i]):
                    checks.append((self.value(i, v, False),
                                   (p, (self.weights[i] * v % p,))))
        self.valid = tuple(checks)

    def time(self, digits):
        assert len(digits) == len(self.weights)
        assert all(0 <= d < limit for d, limit in zip(digits, self.limits))
        return sum(d * w for d, w in zip(digits, self.weights))

    def value(self, i, v, equal=True) -> Test:
        p = self.groups[i][0]
        wanted = self.weights[i] * v % p
        return p, ((wanted,) if equal else tuple(x for x in range(p) if x != wanted))

    def boundary(self, i, final) -> Guard:
        return self.valid + tuple((self.value(j, self.limits[j] - 1 if final else 0),)
                                  for j in range(i, len(self.limits)))


@dataclass(frozen=True)
class Layer:
    fixed: int
    test: Test = (1, (0,))
    yes: int = 0
    no: int = 0

    def mask(self, t):
        p, residues = self.test
        return self.fixed | (self.yes if t % p in residues else self.no)

    def records(self, h, D) -> Iterator[Record]:
        for x in _positions(self.fixed):
            yield x, h, D
        p, residues = self.test
        # Merged tests can allow nearly every residue of a prime product.
        # Pay once for the set, avoiding a full scan per candidate residue.
        allowed = frozenset(residues)
        for r in range(p):
            for x in _positions(self.yes if r in allowed else self.no):
                yield x, h + D * r, D * p


class Narrow:
    def __init__(self, first: int, last: int, clock: TernaryClock, prime_only: bool):
        self.clock = clock
        self.first, self.last = first, last
        self.lanes = list(range(first, last + 1))
        self.space = 4 if prime_only else 2
        self.width = 2 * len(self.lanes) + self.space
        self.base = sum(1 << self.x(i) for i in self.lanes)
        self.rows = [Layer(self.base)]
        self._merged = {}

    def x(self, i):
        if i not in self.lanes:
            raise ValueError("invalid lane")
        return 2 * (i - self.first)

    def pad(self):
        start = max(len(self.rows), self.clock.groups[-1][-1])
        D = next(p for p in _primes() if p > start)
        self.rows.extend([Layer(self.base)] * (D - len(self.rows)))

    @property
    def layers(self):
        return len(self.rows) * self.clock.size

    def records(self) -> Iterator[Record]:
        for h, row in enumerate(self.rows):
            yield from row.records(h, len(self.rows))

    def clauses(self, guard: Guard):
        for tests in guard:
            if len(tests) == 1 or self.space == 4:
                yield tests
                continue
            if tests not in self._merged:
                m = lcm(*(p for p, _ in tests))
                good = tuple(v for v in range(m)
                             if any(v % p in residues for p, residues in tests))
                self._merged[tests] = ((m, good),)
            yield self._merged[tests]

    def room(self, start: int, end: int):
        """Shift the suffix to reserve the local cells. Return its inverse."""
        base = self.base
        undo = []
        for k in range(self.last, end, -1):
            for x in range(self.x(k), self.x(k) + self.space):
                undo.append(Layer(base))
                base ^= (1 << x) | (1 << (x + 1))
                self.rows.append(Layer(base))
        for k in range(start, end + 1):
            base ^= 1 << self.x(k)
        return base, reversed(undo)

    def clear(self, i: int, guard: Guard):
        base, undo = self.room(i, i)
        x = self.x(i)
        for tests in self.clauses(guard):
            A = tests[0]
            if self.space == 2:
                # Failure of A lets the path move from 0 to 2.
                self.rows.append(Layer(base, A, 5 << x, 2 << x))
            else:
                # Transfer from the smaller path to the larger one
                # exactly when both tests of a clause fail.
                B = tests[-1]
                self.rows.append(Layer(base | (1 << (x+3)), A, 1 << x, 2 << x))
                self.rows.append(Layer(base | (1 << x), B, 8 << x, 4 << x))
        top = 2 if self.space == 2 else 3
        for y in range(x + top, x - 1, -1):
            self.rows.append(Layer(base | (1 << y)))
        self.rows.extend(undo)

    def copy(self, source: int, target: int, guard: Guard):
        lo, hi = sorted((source, target))
        if hi != lo+1:
            raise ValueError("adjacent lanes only")
        base, undo = self.room(lo, hi)
        x, e = self.x(lo), 2 + self.space
        for y in range(3, e+1):
            self.rows.append(Layer(base | (1 << x) | (1 << (x + y))))

        def at(i):
            return 1 << (x + (i if source < target else e - i))

        sides = base | at(0) | at(e)
        self.rows.append(Layer(base | at(1) | at(e)))
        for k in range(2, e//2 + 1):
            self.rows.append(Layer(sides | at(k)))
        mid = at(e // 2)
        for tests in self.clauses(guard):
            if len(tests) == 1:
                self.rows.append(Layer(sides, tests[0], mid, 0))
            else:
                # A false followed by B false jumps from 2 to 4
                # and cannot be crossed. The positions are otherwise
                # at distance 0 or 1.
                A, B = tests
                self.rows.append(Layer(sides | mid))
                self.rows.append(Layer(sides, A, mid, at(2)))
                self.rows.append(Layer(sides, B, mid, at(4)))
                self.rows.append(Layer(sides | mid))
        for k in range(e//2, e-1):
            self.rows.append(Layer(sides | at(k)))
        self.rows.append(Layer(base | at(0) | at(e-1)))
        self.rows.append(Layer(sides))
        for y in range(e-1, 1, -1):
            self.rows.append(Layer(base | (1 << x) | (1 << (x + y))))
        self.rows.extend(undo)

    def carry(self, source: int, target: int, guard: Guard, retain=False):
        step = 1 if source < target else -1
        for i in range(source, target, step):
            self.copy(i, i + step, guard)
        for i in range(source + step * int(retain), target, step):
            self.clear(i, guard)


def reduce_bounded(formula: Formula, prime_only: bool) -> Narrow:
    """Compile one formula with the conventions in the module docstring."""
    if (formula.parameters or formula.prefix[0] != "A"
            or any(not 1 <= len(c) <= 3 for c in formula.clauses)):
        raise ValueError("closed prefix starting with A and nonempty clauses of size <=3")
    n = len(formula.prefix)
    clock = TernaryClock(n, len(formula.clauses))
    ends_E = formula.prefix[-1] == "E"
    outer = formula.blocks[:-1] if ends_E else formula.blocks
    b = len(outer)
    prog = Narrow(-b, b + int(ends_E), clock, prime_only)
    assert len(prog.lanes) == 1 + sum(u != v for u, v in zip(formula.prefix, formula.prefix[1:]))
    first = clock.boundary(0, False)
    for lane in prog.lanes:
        if lane:
            prog.clear(lane, first)
    for index, (i, j) in enumerate(outer):
        right = b - index + int(ends_E)
        prog.carry(0, right, clock.boundary(i, False))
        prog.carry(right, 0, clock.boundary(j, False), retain=True)

    # A selector names a literal in each clause, repeating the last
    # literal when a clause has fewer than three positions.
    all_selected = list(clock.valid)
    for index, clause in enumerate(formula.clauses):
        for position in range(3):
            lit = clause[min(position, len(clause) - 1)]
            all_selected.append((clock.value(n + index, position, False),
                                 clock.value(abs(lit) - 1, int(lit > 0))))
    if ends_E:
        prog.copy(0, 1, tuple(all_selected))
        reset = clock.boundary(formula.blocks[-1][0], True)
        prog.clear(0, reset)
        prog.carry(1, 0, reset)
    else:
        prog.clear(0, tuple(all_selected))

    for index in reversed(range(b)):
        i, j = outer[index]
        left, right = index - b, b - index + int(ends_E)
        prog.carry(0, left, clock.boundary(j, True))
        prog.clear(right, clock.boundary(i, True))
        prog.carry(left, 0, clock.boundary(i, True))
    prog.pad()
    return prog
