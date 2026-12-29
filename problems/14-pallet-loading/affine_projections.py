"""Vertical 2-by-3 slot projections, arithmetic records and the QBF reduction.

A record (x, r, d) prescribes one width-two interval starting at x on
each sampled row 3*j with 0 <= j < J and j == r (mod d).
The board is W by 3*J-1. The complete input is W, J, and the records.

The polynomial algorithm nested_complete applies to a divisibility chain.
Reduction functions return a compact schedule. Calling .records() writes
the actual sequence of triples, without expanding its J sampled rows.
"""
from __future__ import annotations

from dataclasses import dataclass
from math import gcd, isqrt, prod
from typing import Iterable, Iterator

Record = tuple[int, int, int]
Clause = tuple[int, ...]
Matrix = tuple[int, ...]  # bit set of targets for each source
Test = tuple[int, tuple[int, ...]]  # modulus and allowed residues
Gate = tuple[int, int]  # 0-based bit number, expected value
Guard = tuple[tuple[Test, ...], ...]  # conjunction of unary/binary disjunctions


def _meet(r: int, d: int, s: int, e: int, limit: int) -> bool:
    """Two residue classes meet in [0, limit)."""
    g = gcd(d, e)
    if (s - r) % g:
        return False
    t = (s - r) // g * pow(d // g, -1, e // g) % (e // g)
    return r + t * d < limit


def legal(width: int, layers: int, records: Iterable[Record]) -> bool:
    """Use binary arithmetic to check all overlaps within sampled rows."""
    if width < 2 or layers < 2:
        return False
    grouped: dict[int, list[tuple[int, int]]] = {}
    for x, r, d in records:
        if not (0 <= x <= width - 2 and 0 <= r < d):
            return False
        for y in (x - 1, x, x + 1):
            for s, e in grouped.get(y, ()):
                if _meet(r, d, s, e, layers):
                    return False
        grouped.setdefault(x, []).append((r, d))
    return True


def _product(left: Matrix, right: Matrix) -> Matrix:
    def image(bits: int) -> int:
        out = 0
        while bits:
            low = bits & -bits
            out |= right[low.bit_length() - 1]
            bits ^= low
        return out
    return tuple(map(image, left))


def _power(mat: Matrix, n: int) -> Matrix:
    ans = tuple(1 << k for k in range(len(mat)))
    while n:
        if n & 1:
            ans = _product(ans, mat)
        n >>= 1
        if n:
            mat = _product(mat, mat)
    return ans


class Nested:
    """Products over a divisibility chain, with prefix queries in binary.

    Each level partitions a period into cells cut at its own special rows
    and at the endpoints inherited from longer periods. Tables are built
    from shortest to longest. No row-by-row iteration is used.
    """

    def __init__(self, width: int, layers: int, records: Iterable[Record]):
        self.data = tuple(records)
        if not legal(width, layers, self.data):
            raise ValueError("invalid projection")
        self.layers = layers
        self.periods = sorted({1} | {d for _, _, d in self.data})
        if any(e % d for d, e in zip(self.periods, self.periods[1:])):
            raise ValueError("periods do not form a divisibility chain")
        self.xs = sorted({x for x, _, _ in self.data})
        self.key = {x: k for k, x in enumerate(self.xs)}
        self.unit = tuple(1 << k for k in range(len(self.xs)))
        self.near = tuple(sum(1 << k for k, x in enumerate(self.xs)
                              if abs(x - y) <= 1) for y in self.xs)

    def _row(self, j: int, upto: int) -> Matrix:
        mask = 0
        for x, r, d in self.data:
            if d <= upto and j % d == r:
                mask |= 1 << self.key[x]
        return tuple(m & mask for m in self.near)

    def prefix(self, stop: int) -> Matrix:
        if not 0 <= stop <= self.layers:
            raise ValueError("prefix outside the board")
        # At each level cut endpoints from all longer periods suffice.
        old = 1
        table: dict[tuple[int, int], Matrix] = {(0, 1): self._row(0, 1)}

        def span(a: int, b: int) -> Matrix:
            if a == b:
                return self.unit
            u, i = divmod(a, old)
            v, j = divmod(b, old)
            if u == v:
                return table[i, j]
            first = table[i, old]
            whole = _power(table[0, old], v - u - 1)
            last = table[0, j] if j else self.unit
            return _product(_product(first, whole), last)

        for d in self.periods[1:]:
            ends = {0, d, stop % d}
            for _, r, e in self.data:
                if e >= d:
                    ends.update((r % d, (r + 1) % d))
            cuts = sorted(ends)
            special = {r for _, r, e in self.data if e == d}
            chunks = [self._row(a, d) if a in special else span(a, b)
                      for a, b in zip(cuts, cuts[1:])]
            table = {}
            for i, a in enumerate(cuts[:-1]):
                running = self.unit
                for k in range(i, len(chunks)):
                    running = _product(running, chunks[k])
                    table[a, cuts[k + 1]] = running
            old = d
        return span(0, stop)

    def feasible(self) -> bool:
        return not any(self.prefix(self.layers))

    def bottom(self, j: int, x: int) -> int:
        """A canonical placement. Call on slots of feasible data."""
        if not (0 <= j < self.layers and any(
                y == x and j % d == r for y, r, d in self.data)):
            raise ValueError("no such slot")
        reachable = any(mask & (1 << self.key[x]) for mask in self.prefix(j + 1))
        return 3 * j - int(not reachable)


def nested_complete(width: int, layers: int, records: Iterable[Record]) -> bool:
    """Separate components first. This covers prime powers dividing J."""
    data = sorted(records)
    if not legal(width, layers, data):
        return False
    start = 0
    while start < len(data):
        end = start + 1
        while end < len(data) and data[end][0] - data[end - 1][0] <= 1:
            end += 1
        if not Nested(width, layers, data[start:end]).feasible():
            return False
        start = end
    return True


@dataclass(frozen=True)
class Formula:
    """Prenex Boolean formula in CNF.

    A/E mean universal/existential. Literals are signed one-based indices.
    Quantified variables come first. Free parameters, if any, come last.
    """
    prefix: str
    clauses: tuple[Clause, ...]
    parameters: int = 0

    def __post_init__(self) -> None:
        if (not self.prefix or set(self.prefix) - {"A", "E"}
                or self.parameters < 0):
            raise ValueError("give a nonempty prefix of A and E")
        if any(not 1 <= abs(lit) <= len(self.prefix) + self.parameters
               for clause in self.clauses for lit in clause):
            raise ValueError("bad literal index")

    @property
    def blocks(self) -> list[tuple[int, int]]:
        """The half-open index ranges of the maximal existential blocks."""
        out = []
        i = 0
        while i < len(self.prefix):
            if self.prefix[i] == "A":
                i += 1
            else:
                j = i + 1
                while j < len(self.prefix) and self.prefix[j] == "E":
                    j += 1
                out.append((i, j))
                i = j
        return out


def _primes() -> Iterator[int]:
    p = 2
    while True:
        if all(p % q for q in range(2, isqrt(p) + 1)):
            yield p
        p += 1


class Clock:
    """Order all bit strings by sums of weights readable modulo small primes."""

    def __init__(self, bits: int):
        if bits < 1:
            raise ValueError("at least one bit")
        stream = _primes()
        previous = 1
        self.groups: list[tuple[int, ...]] = []
        for _ in range(bits):
            current = 1
            primes = []
            while current < 2 * previous:
                p = next(stream)
                current *= p
                primes.append(p)
            self.groups.append(tuple(primes))
            previous = current
        self.size = prod(prod(group) for group in self.groups)
        self.weights = tuple(self.size // prod(group) for group in self.groups)
        tests: list[tuple[Test, ...]] = []
        for w, group in zip(self.weights, self.groups):
            h = group[0]
            for p in group:
                tests.append(((p, (0, w % p)),))
            for p in group[1:]:
                # Both residues must encode the same bit. The two
                # disjunctions use just one small prime per test.
                tests.append(((h, (0,)), (p, (w % p,))))
                tests.append(((h, (w % h,)), (p, (0,))))
        self.valid = tuple(tests)

    def time(self, bits: Iterable[int]) -> int:
        bits = tuple(bits)
        if len(bits) != len(self.weights) or set(bits) - {0, 1}:
            raise ValueError("wrong bit vector")
        return sum(w * v for w, v in zip(self.weights, bits))

    def guard(self, gates: Iterable[Gate]) -> Guard:
        out = list(self.valid)
        for i, v in gates:
            p = self.groups[i][0]
            out.append(((p, (v * self.weights[i] % p,)),))
        return tuple(out)


@dataclass(frozen=True)
class Row:
    """A set of unconditional starts and at most one gated start."""
    base: int
    extra: int = 0
    test: Test = (1, (0,))
    negate: bool = False

    def mask(self, t: int) -> int:
        d, residues = self.test
        if (t % d in residues) != self.negate:
            return self.base | self.extra
        return self.base

    def records(self, offset: int, length: int) -> Iterator[Record]:
        mask = self.base
        while mask:
            bit = mask & -mask
            yield bit.bit_length() - 1, offset, length
            mask ^= bit
        if self.extra:
            modulus, residues = self.test
            for r in range(modulus):
                if (r in residues) != self.negate:
                    yield (self.extra.bit_length() - 1,
                           offset + length * r, length * modulus)


class Program:
    """Guarded operations on ordered lanes -radius,...,radius."""

    def __init__(self, radius: int, clock: Clock):
        if radius < 0:
            raise ValueError("negative radius")
        self.radius = radius
        self.clock = clock
        self.width = 16 * radius + 10
        self.centres = sum(1 << self.x(i) for i in range(-radius, radius + 1))
        self.rows = [Row(self.centres)]
        self.probe: int | None = None
        self.parameters: int | None = None

    def x(self, lane: int) -> int:
        if not -self.radius <= lane <= self.radius:
            raise ValueError("no such lane")
        return 2 + 8 * (self.radius + lane)

    @property
    def layers(self) -> int:
        return self.clock.size * len(self.rows)

    def records(self) -> Iterator[Record]:
        for offset, row in enumerate(self.rows):
            yield from row.records(offset, len(self.rows))

    def pad(self) -> None:
        """Use a new prime base so all record periods divide squarefree J."""
        d = max(len(self.rows), self.clock.groups[-1][-1]) + 1
        while any(d % i == 0 for i in range(2, isqrt(d) + 1)):
            d += 1
        self.rows.extend([Row(self.centres)] * (d - len(self.rows)))

    def _bridge(self, centres: int, source: int, dest: int,
                guard: Guard, negate: bool = False) -> None:
        """Copy, retaining both lanes. The middle visits each guard in order."""
        step = 1 if source < dest else -1
        half = abs(dest - source) // 2
        if half not in (2, 4) or not guard:
            raise ValueError("invalid bridge")
        for k in range(1, 2 * half):
            bit = 1 << (source + k * step)
            if k == 1:
                start = (centres ^ (1 << source)) | (1 << (source - step))
                self.rows.append(Row(start | bit))
            elif k == 2 * half - 1:
                end = (centres ^ (1 << dest)) | (1 << (dest + step))
                self.rows.append(Row(end | bit))
            elif k == half:
                for clause in guard:
                    if len(clause) == 1:
                        self.rows.append(Row(centres, bit, clause[0], negate))
                    elif len(clause) == 2 and half == 4 and not negate:
                        # Two parallel positions at distances 3 and 5.
                        # Only one varies on each of the two middle rows.
                        self.rows.append(Row(centres | bit))
                        self.rows.append(Row(centres | (bit << 1), bit >> 1,
                                             clause[0]))
                        self.rows.append(Row(centres | (bit >> 1), bit << 1,
                                             clause[1]))
                        self.rows.append(Row(centres | bit))
                    else:
                        raise ValueError("unsupported clause")
            else:
                self.rows.append(Row(centres | bit))
        self.rows.append(Row(centres))

    def copy(self, i: int, j: int, guard: Guard) -> None:
        if abs(i - j) != 1:
            raise ValueError("only adjacent copies are primitive")
        self._bridge(self.centres, self.x(i), self.x(j), guard)

    def clear(self, i: int, guard: Guard) -> None:
        """Retain this lane precisely when some disjunction fails."""
        source = self.x(i)
        aux = source + 4
        pool = self.centres | (1 << aux)
        self.rows.append(Row(pool))
        for clause in guard:
            self._bridge(pool, source, aux, tuple((test,) for test in clause),
                         negate=True)
        keep = self.centres ^ (1 << source)
        self.rows.extend(Row(keep | (1 << x)) for x in range(aux, source - 1, -1))

    def carry(self, source: int, dest: int, guard: Guard,
              *, retain: bool = False) -> None:
        """OR into dest through empty intermediate lanes, then empty them."""
        if source == dest:
            raise ValueError("a transfer needs distinct endpoints")
        step = 1 if source < dest else -1
        for i in range(source, dest, step):
            self.copy(i, i + step, guard)
        for i in range(source + step * int(retain), dest, step):
            self.clear(i, guard)

    def evaluate(self, formula: Formula, offset: int, condition: tuple[Gate, ...]) -> None:
        """Emit the operations performed at one valid time in a truth table.

        'offset' is the index of its first quantified bit in the clock.
        Preceding clock bits hold free parameters and a selector, if any.
        """
        n = len(formula.prefix)
        blocks = formula.blocks

        def suffix(first: int, value: int) -> Guard:
            return self.clock.guard(condition + tuple(
                (offset + i, value) for i in range(first, n)))

        for idx, (a, b) in enumerate(blocks):
            k = len(blocks) - idx
            self.carry(0, k, suffix(a, 0))
            self.carry(k, 0, suffix(b, 0), retain=True)
        for clause in formula.clauses:
            tests = []
            for literal in clause:
                bit = abs(literal) - 1
                i = offset + bit if bit < n else bit - n
                tests.append((i, int(literal < 0)))
            self.clear(0, self.clock.guard(condition + tuple(tests)))
        for idx in reversed(range(len(blocks))):
            a, b = blocks[idx]
            k = len(blocks) - idx
            self.carry(0, -k, suffix(b, 1))
            self.clear(k, suffix(a, 1))
            self.carry(-k, 0, suffix(a, 1))


def reduce_formula(formula: Formula) -> Program:
    """The projection is feasible precisely when this closed QBF is false."""
    if formula.parameters:
        raise ValueError("closed formula required")
    n = len(formula.prefix)
    prog = Program(len(formula.blocks), Clock(n))
    initial = prog.clock.guard((i, 0) for i in range(n))
    for lane in range(-prog.radius, prog.radius + 1):
        if lane:
            prog.clear(lane, initial)
    prog.evaluate(formula, 0, ())
    prog.pad()
    return prog


def query_program(yes: Formula, no: Formula) -> Program:
    """Visit all parameters. A probe follows the first formula for each.

    For complementary yes/no values, the input is feasible. At its probe
    the bottom is fixed at the sample for true and below it for false.
    Call with equally many quantified variables (pad with dummies).
    """
    r, n = yes.parameters, len(yes.prefix)
    if no.parameters != r or len(no.prefix) != n:
        raise ValueError("unequal parameter or quantified lengths")
    count = r + 1 + n
    prog = Program(max(len(yes.blocks), len(no.blocks)) + 1, Clock(count))
    left, right = -prog.radius, prog.radius
    initial = prog.clock.guard((i, 0) for i in range(count))
    for lane in range(left + 1, right + 1):
        prog.clear(lane, initial)
    prog.carry(left, 0, prog.clock.guard((i, 0) for i in range(r, count)),
               retain=True)
    prog.evaluate(yes, r + 1, ((r, 0),))
    prog.probe = len(prog.rows) - 1
    prog.parameters = r
    prog.evaluate(no, r + 1, ((r, 1),))
    prog.carry(0, right, prog.clock.guard((i, 1) for i in range(r, count)))
    prog.clear(left, prog.clock.guard((i, 1) for i in range(count)))
    prog.pad()
    return prog


def probe_slot(prog: Program, bits: tuple[int, ...]) -> tuple[int, int]:
    """The sampled index and abscissa for one parameter string."""
    if prog.probe is None or len(bits) != prog.parameters:
        raise ValueError("not a query schedule or bad input length")
    n = len(prog.clock.weights) - len(bits) - 1
    t = prog.clock.time(bits + (0,) + (1,) * n)
    return t * len(prog.rows) + prog.probe, prog.x(0)


def width_four(formula: Formula) -> tuple[int, int, list[Record]]:
    """Reduce existential CNF with at most three literals per clause to width four.

    In this reduction feasibility, rather than a path, means truth.
    """
    if (formula.parameters or "A" in formula.prefix
            or any(len(c) > 3 for c in formula.clauses)):
        raise ValueError("closed existential formula with at most three literals per clause")
    stream = _primes()
    primes = [next(stream) for _ in formula.prefix]
    period = next(stream)
    length = 3 + len(primes) + len(formula.clauses)
    while period < length:
        period = next(stream)
    data = [(0, 0, period), (2, length - 2, period)]
    data.extend((1, h, period) for h in range(length - 1, period))
    for h, p in enumerate(primes, 1):
        for r in range(p):
            for x in ((0, 2) if r < 2 else (1,)):
                data.append((x, h + period * r, p * period))
    for h, clause in enumerate(formula.clauses, 1 + len(primes)):
        m = prod({primes[abs(lit) - 1] for lit in clause})
        for r in range(m):
            passes = any(r % primes[abs(lit) - 1] == int(lit > 0)
                         for lit in clause)
            for x in ((0, 2) if passes else (1,)):
                data.append((x, h + period * r, m * period))
    return 4, period * prod(primes), data


def width_five(formula: Formula) -> tuple[int, int, list[Record]]:
    """Use only D and D*p. Every time chooses bits and a witness per clause."""
    if (formula.parameters or "A" in formula.prefix
            or any(not 1 <= len(c) <= 3 for c in formula.clauses)):
        raise ValueError("closed existential CNF with clause lengths one to three")
    stream = _primes()
    next(stream)  # all primes used below are at least three
    primes = [next(stream) for _ in formula.prefix]
    selectors = [next(stream) for _ in formula.clauses]
    period = next(stream)
    pairs = sum(map(len, formula.clauses))
    while period < 2 * pairs + 4:
        period = next(stream)
    data = [(0, 0, period)]
    h = 1
    for clause, p in zip(formula.clauses, selectors):
        for idx, lit in enumerate(clause):
            data.append((3, h, period))
            for v in range(p):
                low = int(v % len(clause) == idx)
                data.append((low, h + v * period, period * p))
            h += 1
            data.append((0, h, period))
            q = primes[abs(lit) - 1]
            for v in range(q):
                high = 3 if v % 2 == int(lit > 0) else 2
                data.append((high, h + v * period, period * q))
            h += 1
    data.extend((3 - k, h + k, period) for k in range(3))
    data.extend((0, j, period) for j in range(h + 3, period))
    return 5, period * prod(primes) * prod(selectors), data


def width_four_prime_test(layers: int, records: Iterable[Record]) -> bool:
    """Decide completion at width four under the D, D*p promise (unary periods).

    Periods divide layers. Complexity is polynomial in the record count,
    largest numerical period and bit length of layers. For this function
    the promised common prime and smaller co-factors are checked explicitly.
    """
    data = list(records)
    if not legal(4, layers, data):
        return False
    periods = sorted({d for _, _, d in data})
    if any(layers % d for d in periods):
        raise ValueError("each period must divide the layer count")
    if not periods:
        return True
    D = gcd(*periods)
    if len(periods) == 1:
        # A lone period may be D or D*p. In the latter case the first
        # prime factor must be the smaller one. Check the quotient below.
        D //= next((q for q in range(2, isqrt(D) + 1) if D % q == 0), 1)
    factors = {d // D for d in periods} - {1}
    if (D < 2 or max(factors, default=1) >= D
            or any(q % p == 0 for q in {D} | factors
                   for p in range(2, isqrt(q) + 1))):
        raise ValueError("expected periods D or D*p, with p < D prime")
    if len(periods) == 1:
        return nested_complete(4, layers, data)
    return _width_four_by_gaps(layers, data)


def width_four_two_factors(layers: int, records: Iterable[Record]) -> bool:
    """Bit-polynomial for periods dividing layers with <=2 prime factors.

    Count factors with multiplicity. This is a promise algorithm and need
    not factor periods. It works more generally when the explicit guards
    in _width_four_by_gaps hold. For unary D and D*p shape validation
    use width_four_prime_test.
    """
    data = list(records)
    if not legal(4, layers, data):
        return False
    if any(layers % d for _, _, d in data):
        raise ValueError("each period must divide the layer count")
    return _width_four_by_gaps(layers, data)


def _width_four_by_gaps(layers, data):
    # First count occupied layers by single and pair incidences.
    occupied = sum(layers // d for _, _, d in data)
    for i, (x, r, d) in enumerate(data):
        for y, s, e in data[:i]:
            g = gcd(d, e)
            if abs(x - y) == 2 and (s - r) % g == 0:
                occupied -= layers // (d * e // g)
    if occupied < layers:
        return True
    barriers = [d for x, _, d in data if x == 1]
    if not barriers:
        return all(sum(layers // d for x, _, d in data if x == side) < layers
                   for side in (0, 2))
    d0 = min(barriers)
    if d0 > len(data)**2:
        raise ValueError("middle period too large for the two-factor promise")
    # Every period shares a factor with d0 (unless d0=1, when the board
    # consists entirely of the middle start). The nontrivial quotients
    # are primes on promised inputs. Only pairwise coprimality is needed.
    if d0 == 1:
        return False
    moduli = {d // gcd(d, d0) for _, _, d in data} - {1}
    if any(gcd(a, b) != 1 for a in moduli for b in moduli if a < b):
        raise ValueError("non-coprime distinct residual moduli")
    size = layers // d0
    repeat = size // prod(moduli)
    rules = {x: [] for x in (0, 1, 2)}
    for x, r, d in data:
        common = gcd(d, d0)
        q = d // common
        inv = pow(d0 // common, -1, q)
        rules[x].append((r, common, q, inv))

    def possible(h, gap, left, right):
        # The earlier endpoint is d0*t+h. Forbid the opposite start at
        # each endpoint and the middle start on the entire interval.
        bad = {q: set() for q in moduli}
        for x, low, high in ((1, 0, gap), (right, 0, 0), (left, gap, gap)):
            for r, common, q, inv in rules[x]:
                first = low + (r - h - low) % common
                if first > high:
                    continue
                if q == 1:
                    return False
                for delta in range(first, high + 1, common):
                    bad[q].add(((r - h - delta) // common * inv) % q)
                if len(bad[q]) == q:
                    return False
        count = repeat * prod(q - len(denied) for q, denied in bad.items())
        if h + gap >= d0 and all((size - 1) % q not in denied
                                 for q, denied in bad.items()):
            count -= 1
        return count > 0

    return any(possible(h, gap, left, right)
               for h in range(d0)
               for gap in range(1, d0)
               for left, right in ((0, 2), (2, 0)))
