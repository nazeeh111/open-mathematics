"""Exact reference learner for monotone Boolean functions with local union bounds.

Words, rows and sets of indices are integer masks.
The first four kinds are the negative and positive columns, then the
negative and positive rows. Two optional kinds keep only the bits forced
by the opposite row and the direction. Row identities persist on a path.
"""

from __future__ import annotations

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from math import gcd, prod
from typing import Callable, Iterable

Tree = int | tuple[int, "Tree", "Tree"]
Selection = tuple[int, ...]
Record = tuple[int, ...]  # direction twice, row ids and optional core ids


class TrialRejected(RuntimeError):
    """A trial or union enumeration exceeded its bounds."""


class QueryLimit(RuntimeError):
    """The next real oracle call would exceed the query budget."""


class _Reject(TrialRejected):
    """Distinguish internal rejections from exceptions raised by the oracle."""


class _Repair(Exception):
    """A changing edge needs a prime missing from the frozen lists."""


def evaluate(tree: Tree, word: int) -> int:
    """Follow high branches on set bits and low branches on unset bits."""
    while isinstance(tree, tuple):
        bit, low, high = tree
        tree = high if word & bit else low
    return tree


def _bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def _integer(value, name, minimum=0):
    if type(value) is not int or value < minimum:
        raise ValueError(f"{name} must be an integer >= {minimum}")


def _extend(table, generator, index, cap=None):
    # All old representatives cost less than any using the new bit.
    # Insertion order visits them in increasing cost, preserving that order.
    for union, subset in tuple(table.items()):
        new = union | generator
        if new not in table:
            if cap is not None and len(table) >= cap:
                raise TrialRejected("union count exceeds cap")
            table[new] = subset | (1 << index)


def unions(generators: Iterable[int], cap: int | None = None) -> dict[int, int]:
    """Map each union to the least integer subset mask producing it.

    Bit i denotes generator i. The cap includes the empty union.
    """
    if cap is not None:
        _integer(cap, "cap")
        if cap == 0:
            raise TrialRejected("the empty union already exceeds cap")
    table = {0: 0}
    for i, generator in enumerate(generators):
        _integer(generator, "generator")
        _extend(table, generator, i, cap)
    return table


def entropy_floors(representatives: dict[int, int], m: int) -> list[int]:
    """Floor m times each successive conditional entropy, low bit first.

    Input is the complete unions() table for m generators. All comparisons
    use integers, including when a scaled entropy is exactly integral.
    """
    _integer(m, "m")
    size = len(representatives)
    if not size or any(x < 0 or x.bit_length() > m for x in representatives.values()):
        raise ValueError("expected representatives on m bits")
    previous = size**size
    result = []
    for j in range(1, m + 1):
        mask = (1 << j) - 1
        counts = Counter(x & mask for x in representatives.values())
        current = prod(c**c for c in counts.values())
        # floor(log2(x)) = bit_length(floor(x)) - 1 for x >= 1.
        common = gcd(previous, current)
        quotient = (previous // common)**m // (current // common)**m
        result.append((quotient.bit_length() - 1) // size)
        previous = current
    return result


class _Cache:
    def __init__(self, oracle, n, s, limit, stats):
        self.oracle = oracle
        self.full = (1 << n) - 1
        self.s = s
        self.limit = limit
        self.stats = stats
        self.rows = ({}, {})
        self.queries = 0
        self.primes = 0

    def _query(self, word):
        if self.queries >= self.limit:
            raise QueryLimit("membership query budget exhausted")
        self.queries += 1
        self.stats["queries"] = self.queries
        answer = self.oracle(word)
        if not isinstance(answer, int) or answer not in (0, 1):
            raise ValueError("membership answers must be Boolean")
        return int(answer)

    def ask(self, word):
        """Return a sign and a global prime of that sign covering word."""
        for sign, rows in enumerate(self.rows):
            adverse = self.full ^ word if sign else word
            for row in rows.values():
                if not row & adverse:
                    return sign, row

        if self.primes >= self.s:
            raise ValueError("the prime count would exceed s")
        sign = self._query(word)
        prime = word if sign else self.full ^ word
        for bit in _bits(prime):
            if self._query(word ^ bit) == sign:
                word ^= bit
                prime ^= bit
        if any(not prime & other for other in self.rows[1 - sign].values()):
            raise ValueError("opposite primes contradict monotonicity")
        self.rows[sign][1 << self.primes] = prime
        self.primes += 1
        self.stats["primes"] = self.primes
        return sign, prime


def _covered(record, selected):
    return any(index & mask for index, mask in zip(record, selected))


@dataclass
class _Face:
    ones: int
    free: int
    rows: tuple[dict[int, int], ...]
    weights: dict[Record, Fraction]

    @classmethod
    def freeze(cls, cache, cores=True):
        negative, positive = (side.copy() for side in cache.rows)
        # Core lookups can populate cache. The lists for this attempt
        # remain frozen, including during a failed attempt.
        bits = cache.full
        neg_core, pos_core = {}, {}
        weights = {}
        for a, zeros in negative.items():
            for b, ones in positive.items():
                direction = zeros & ones
                if direction.bit_count() != 1:
                    continue
                record = (direction, direction, a, b)
                if cores:
                    # Extremal endpoints on the changing edge. A required
                    # bit must occur in every witness for that endpoint.
                    index = 1 << len(weights)
                    lo = ones ^ direction
                    hi = (bits ^ zeros) | direction
                    neg_core[index] = direction | sum(
                        bit for bit in _bits(zeros ^ direction) if cache.ask(lo | bit)[0])
                    pos_core[index] = direction | sum(
                        bit for bit in _bits(ones ^ direction) if not cache.ask(hi ^ bit)[0])
                    record += (index, index)
                weights[record] = Fraction(1)
        rows = (negative, positive)
        if cores:
            rows += (neg_core, pos_core)
        return cls(0, bits, rows, weights)

    def child(self, bit, answer, selected, boost):
        rows = tuple(
            {i: row & ~bit for i, row in side.items() if sign == answer or not row & bit}
            for sign, side in enumerate(self.rows[:2])
        )
        weights = {}
        for record, weight in self.weights.items():
            if record[2] in rows[0] and record[3] in rows[1]:
                if boost is not None and not _covered(record, selected):
                    weight *= boost
                weights[record] = weight
        if len(self.rows) > 2:
            rows += tuple(
                {r[4]: side[r[4]] & ~bit for r in weights}
                for side in self.rows[2:]
            )
        return _Face(self.ones | (bit * answer), self.free ^ bit, rows, weights)

    def verify(self, cache):
        """Certify a constant or find a pivotal pair for the next pass."""
        word = self.ones
        low, negative = cache.ask(word)
        high, _ = cache.ask(word | self.free)
        if low == high:
            return low
        if low:
            raise ValueError("decreasing corner answers")
        for bit in _bits(self.free):
            word |= bit
            answer, row = cache.ask(word)
            if answer:
                if negative & row != bit:
                    raise ValueError("inconsistent witnesses on a changing edge")
                raise _Repair
            negative = row
        raise ValueError("inconsistent corner answers")


def _columns(rows, allowed):
    """Transpose a row dictionary, omitting empty columns."""
    columns = {}
    for index, row in rows.items():
        for bit in _bits(row & allowed):
            columns[bit] = columns.get(bit, 0) | index
    return columns


def _overflow(face, selected, h):
    """Return the rounded direction on the first prefix crossing 2**h."""
    for kind, mask in enumerate(selected):
        rows = face.rows[kind if kind < 2 else kind - 2]
        ground_size = len(rows) if kind < 2 else face.free.bit_count()
        if min(mask.bit_count(), ground_size) <= h:
            continue
        generators = _columns(rows, mask) if kind < 2 else rows
        table = {0: 0}
        indices = []
        for index in _bits(mask):
            _extend(table, generators.get(index, 0), len(indices))
            indices.append(index)
            if len(table) > 1 << h:
                floors = entropy_floors(table, len(indices))
                return kind, dict(zip(indices, floors))
    return None


def _split(face, remaining, total, b):
    """Find a heavy name and mark the answer killing more residual weight."""
    incidence = Counter()
    for record, weight in remaining.items():
        support = face.rows[0][record[2]] | face.rows[1][record[3]]
        for bit in _bits(support):
            incidence[bit] += weight
    for bit, weight in incidence.items():
        if b * weight >= total:
            killed = [
                sum(w for r, w in remaining.items() if face.rows[sign][r[2 + sign]] & bit)
                for sign in (0, 1)
            ]
            # A one kills negative rows, a zero kills positive rows.
            return bit, int(killed[0] > killed[1])
    return None


def _search(face, b, h, limit, stats):
    # Scores store 512*z. Hence the threshold is 8 and the step size is 1.
    scores = [{} for _ in range(2 + len(face.rows))]
    for step in range(limit + 1):
        selected = tuple(sum(i for i, z in side.items() if z >= 8) for side in scores)
        overflow = _overflow(face, selected, h)
        if overflow is None:
            remaining = {r: w for r, w in face.weights.items() if not _covered(r, selected)}
            if not remaining:
                return selected, None
            total = sum(remaining.values())
            split = _split(face, remaining, total, b)
            if split is not None:
                return selected, split

        if step == limit:
            raise _Reject("search update cap reached")
        if overflow is not None:
            kind, floors = overflow
            side = scores[kind]
            scale = sum(floors.values())
            for i, count in floors.items():
                side[i] = max(0, side[i] - Fraction(count, scale))
            stats["down_steps"] += 1
        else:
            for kind, side in enumerate(scores):
                mass = Counter()
                for record, weight in remaining.items():
                    mass[record[kind]] += weight
                for i, weight in mass.items():
                    side[i] = min(512, side.get(i, 0) + Fraction(weight, total))
            stats["up_steps"] += 1


def _exhaust(face, selected, h):
    for kind, mask in enumerate(selected):
        if not mask:
            continue
        sign = kind % 2
        rows = face.rows[sign if kind < 2 else kind - 2]
        if kind < 2:
            columns = _columns(rows, mask)
        else:
            chosen = {i: row for i, row in rows.items() if i & mask}
            columns = _columns(chosen, face.free)
        if not columns:
            continue
        cap = None if len(columns) <= 2 * len(selected) * h else 1 << (2 * len(selected) * h)
        try:
            family = unions(columns.values(), cap)
        except TrialRejected as exc:
            raise _Reject("final collection exceeds the union bound") from exc
        for bit, column in columns.items():
            misses = sum(1 for union in family if column & ~union)
            if 256 * misses >= len(family):
                return bit, 1 - sign
        raise RuntimeError("no frequent column in a nontrivial family")
    raise RuntimeError("a record survived exhaustion")


@dataclass
class _Path:
    face: _Face
    marks: int
    hits: tuple[Counter, ...]
    finish: Selection | None = None

    def frequent(self, threshold):
        active = (self.face.free, self.face.free, *(sum(side) for side in self.face.rows))
        return tuple(
            mask & sum(i for i, count in hits.items() if count >= threshold)
            for mask, hits in zip(active, self.hits)
        )


def _build(cache, n, b, h, j, depth, marks, search_limit, stats, cores):
    root = _Face.freeze(cache, cores)
    kinds = 2 + len(root.rows)
    boost = Fraction(2 * b + 1, 2 * b)
    work = [_Path(root, 0, tuple(Counter() for _ in range(kinds)))]
    trees = []
    while work:
        path = work.pop()
        if isinstance(path, int):  # postorder marker after both child trees
            high, low = trees.pop(), trees.pop()
            trees.append((path, low, high))
            continue
        face = path.face
        if path.marks > marks:
            raise _Reject("path exceeds the marked-answer bound")
        if depth < n and n - face.free.bit_count() == depth:
            stats["cutoffs"] += 1
            trees.append(0)
            continue
        if not face.weights:
            trees.append(face.verify(cache))
            continue

        finish = path.finish
        if finish is None and path.marks == j:
            finish = path.frequent(j // (2 * kinds))
        if finish is None:
            selected, split = _search(face, b, h, search_limit, stats)
            if split is None:
                finish = selected
        if finish is not None:
            if any(not _covered(r, finish) for r in face.weights):
                raise _Reject("final collections miss a surviving record")
            selected = finish
            bit, mark = _exhaust(face, finish, h)
            stats["exhaustions"] += 1
        else:
            bit, mark = split
            stats["splits"] += 1

        work.append(bit)
        for answer in (1, 0):
            marked = answer == mark
            update = marked and finish is None
            hits = path.hits
            if update:
                hits = tuple(c + Counter(_bits(mask)) for c, mask in zip(hits, selected))
            child = face.child(bit, answer, selected, boost if update else None)
            work.append(_Path(child, path.marks + marked, hits, finish))
    return trees[0]


def learn(oracle: Callable[[int], int], n: int, s: int, epsilon=Fraction(1, 10),
          *, k=None, b=None, h=None, search_limit=None, query_limit=None,
          mark_limit=None, stats=None, cores=True) -> Tree:
    """Learn an increasing function with an s-leaf comparison tree.

    Omit k,b for doubling or pass both for a single trial. Optional smaller
    caps are for experiments. A mark_limit requires a fixed trial. See API.md.
    """
    if type(cores) is not bool:
        raise ValueError("cores must be a Boolean")
    _integer(n, "n")
    _integer(s, "s", 1)
    epsilon = Fraction(epsilon)
    if not 0 < epsilon < 1:
        raise ValueError("epsilon must be strictly between zero and one")
    fixed = k is not None or b is not None
    if fixed:
        _integer(k, "k", 1)
        _integer(b, "b", 1)
    elif mark_limit is not None:
        raise ValueError("mark_limit requires fixed k and b")
    for name, value in (("h", h), ("search_limit", search_limit),
                        ("query_limit", query_limit), ("mark_limit", mark_limit)):
        if value is not None:
            _integer(value, name)

    if stats is None:
        stats = {}
    stats.update(queries=0, primes=0, trials=0, repairs=0, rejections=0,
                 up_steps=0, down_steps=0, splits=0, exhaustions=0, cutoffs=0)
    queries = (n + 1) * s
    kinds = 6 if cores else 4
    steps = 131072 * (2 * n + s + (2 * s * s if cores else 0))
    if query_limit is not None:
        queries = min(queries, query_limit)
    if search_limit is not None:
        steps = min(steps, search_limit)
    cache = _Cache(oracle, n, s, queries, stats)
    ell = (2 * s - 1).bit_length()
    precision = ((epsilon.denominator - 1) // epsilon.numerator).bit_length()
    t = 1
    while True:
        if not fixed:
            k, b = t, (t + ell - 1) // ell
        bound = 128 * k + 1 if h is None else h
        j = 2 * kinds * b * ell
        marks = j + kinds * 256 * 2 * kinds * bound
        if mark_limit is not None:
            marks = min(marks, mark_limit)
        depth = min(n, 4 * (marks + precision))
        stats.update(k=k, b=b, h=bound, depth_limit=depth)
        stats["trials"] += 1
        while True:
            frozen = cache.primes
            try:
                return _build(cache, n, b, bound, j, depth, marks, steps, stats, cores)
            except _Repair:
                if cache.primes == frozen:
                    raise RuntimeError("changing edge supplied no new prime") from None
                stats["repairs"] += 1
            except _Reject as exc:
                stats["rejections"] += 1
                if fixed:
                    raise TrialRejected(str(exc)) from None
                t *= 2
                break
