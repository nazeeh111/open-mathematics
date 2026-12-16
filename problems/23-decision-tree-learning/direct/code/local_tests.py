"""Exact local checks in the direct SAT-to-Set-Cover reduction.

Variables use signed DIMACS literals. All other indices start at zero.
A mask is an integer with one bit per symbol. Symbol zero is a valid
symbol. A zero mask admits no symbol. No routine presumes satisfiability.
"""
from dataclasses import dataclass
from itertools import combinations, product

from erasure import consistent, evaluate


def project(x, ids):
    return sum(((x >> v) & 1) << j for j, v in enumerate(ids))


def violated(clause, x):
    return not any(((x >> (abs(lit) - 1)) & 1) == (lit > 0) for lit in clause)


def subsets(n, cap):
    for k in range(min(n, cap) + 1):
        yield from combinations(range(n), k)


@dataclass(frozen=True)
class Test:
    # Blocks and their masks, then indices of requested input clauses.
    blocks: tuple
    clauses: tuple


@dataclass(frozen=True)
class Cover:
    rows: int
    members: tuple  # indexed by universe elements

    def __post_init__(self):
        if self.rows < 0 or any(not 0 <= r < self.rows for e in self.members for r in e):
            raise ValueError("invalid row")

    def missed(self, selection):
        chosen = set(selection)
        return tuple(j for j, e in enumerate(self.members) if chosen.isdisjoint(e))

    def optimum(self):
        """Tiny-instance reference only. Never called by the reduction."""
        return next((s for s in subsets(self.rows, self.rows) if not self.missed(s)), None)


@dataclass(frozen=True)
class Local:
    variables: int
    clauses: tuple
    generator: tuple   # E, one m-bit integer for each code bit
    blocks: tuple      # tuples of code positions, repetitions allowed
    alphabet: int
    table: tuple       # common inner table, indexed by the H-bit word

    def __post_init__(self):
        if min(self.variables, self.alphabet, len(self.blocks), len(self.generator),
               len(self.table), len(self.table[0])) <= 0:
            raise ValueError("positive dimensions required")
        if any(not 1 <= len(c) <= 3 or any(not 1 <= abs(v) <= self.variables for v in c)
               for c in self.clauses):
            raise ValueError("invalid 3-CNF")
        if any(r < 0 or r.bit_length() > self.variables for r in self.generator):
            raise ValueError("invalid generator")
        if not self.width or any(len(b) != self.width or
                                 any(v not in range(len(self.generator)) for v in b)
                                 for b in self.blocks):
            raise ValueError("invalid block")
        if (len(self.table) != 1 << self.width or
                any(len(t) != self.length or any(a not in range(self.alphabet) for a in t)
                    for t in self.table)):
            raise ValueError("invalid table")

    @property
    def width(self):
        return len(self.blocks[0])

    @property
    def length(self):
        return len(self.table[0])

    @property
    def k(self):
        return len(self.blocks) * self.length

    @property
    def rows(self):
        return self.k * self.alphabet

    def row(self, block, j, a):
        return (block * self.length + j) * self.alphabet + a

    def assignment(self, x):
        if x < 0 or x.bit_length() > self.variables:
            raise ValueError("invalid message")
        y = evaluate(self.generator, x)
        return tuple(self.row(i, j, a) for i, indices in enumerate(self.blocks)
                     for j, a in enumerate(self.table[project(y, indices)]))

    def masks(self, selection):
        out = [[0] * self.length for _ in self.blocks]
        for r in set(selection):
            if r not in range(self.rows):
                raise ValueError("invalid selected row")
            pos, a = divmod(r, self.alphabet)
            i, j = divmod(pos, self.length)
            out[i][j] |= 1 << a
        return tuple(map(tuple, out))

    def accepted_words(self, mask):
        if len(mask) != self.length or any(m < 0 or m >> self.alphabet for m in mask):
            raise ValueError("invalid mask")
        return tuple(w for w, img in enumerate(self.table)
                     if all(m & (1 << a) for m, a in zip(mask, img)))

    def members(self, test):
        return frozenset(self.row(i, j, a) for i, masks in test.blocks
                         for j, mask in enumerate(masks)
                         for a in range(self.alphabet) if not mask & (1 << a))

    def passes(self, x, test):
        """Tiny-instance reference using a complete assignment."""
        y = evaluate(self.generator, x)
        return (not any(violated(self.clauses[c], x) for c in test.clauses)
                and all(project(y, self.blocks[i]) in self.accepted_words(mask)
                        for i, mask in test.blocks))

    def locally_possible(self, test):
        """Test one shared message, by projection and linear extendibility."""
        indices = sorted({abs(lit) - 1 for c in test.clauses for lit in self.clauses[c]})
        options = [self.accepted_words(mask) for _, mask in test.blocks]
        for images in product(*options):
            fixed = [(self.generator[pos], (word >> j) & 1)
                     for word, (i, _) in zip(images, test.blocks)
                     for j, pos in enumerate(self.blocks[i])]
            if not consistent(fixed):
                continue
            for tup in range(1 << len(indices)):
                x = sum(((tup >> j) & 1) << v for j, v in enumerate(indices))
                if any(violated(self.clauses[c], x) for c in test.clauses):
                    continue
                if consistent(fixed + [(1 << i, (x >> i) & 1) for i in indices]):
                    return True
        return False

    def tests(self, cap):
        """All tests, including tests without blocks or without clauses."""
        for bs in subsets(len(self.blocks), cap):
            for flat in product(range(1 << self.alphabet), repeat=self.length * len(bs)):
                masks = tuple((b, flat[i*self.length:(i+1)*self.length])
                              for i, b in enumerate(bs))
                for cs in subsets(len(self.clauses), cap):
                    yield Test(masks, cs)

    def build(self, cap):
        return Cover(self.rows, tuple(self.members(t) for t in self.tests(cap)
                                      if not self.locally_possible(t)))


def draw(variables, clauses, generator, width, count, alphabet, length, bits):
    """Construct the public random object from a stream of independent bits.

    The caller can inject fixed bits for exact replay. The theorem's parameters
    have both powers of two, hence no random modulo operation is needed.
    """
    def choose(size):
        if size <= 0 or size & (size - 1):
            raise ValueError("power of two required")
        value = bits(size.bit_length() - 1)
        if value not in range(size):
            raise ValueError("bad fair-bit source")
        return value

    blocks = tuple(tuple(choose(len(generator)) for _ in range(width)) for _ in range(count))
    table = tuple(tuple(choose(alphabet) for _ in range(length)) for _ in range(1 << width))
    return Local(variables, clauses, generator, blocks, alphabet, table)


def max_respected(table, alphabet, budget):
    """Exact adversarial list recovery check on a small table."""
    length = len(table[0])
    return max(sum(all(m & (1 << a) for m, a in zip(masks, word)) for word in table)
               for masks in product(range(1 << alphabet), repeat=length)
               if sum(m.bit_count() for m in masks) <= budget)


def attainable_patterns(instance, test):
    """Distinct projections after adding the m binary columns one at a time.

    Coordinates start with all selected block bits, including repetitions.
    Each named clause contributes its three unsigned variable values,
    repeating the last literal when the clause is short.
    """
    forms = [instance.generator[i] for b, _ in test.blocks for i in instance.blocks[b]]
    for j in test.clauses:
        c = instance.clauses[j]
        forms.extend(1 << (abs(c[min(i, len(c)-1)])-1) for i in range(3))
    states = {0}
    for v in range(instance.variables):
        column = sum((row >> v & 1) << j for j, row in enumerate(forms))
        states |= {pattern ^ column for pattern in states}
    return states


def possible_by_columns(instance, test):
    """Check both kinds of constraints on a single attainable vector."""
    for pattern in attainable_patterns(instance, test):
        bits = pattern
        accepted = True
        for _, masks in test.blocks:
            word = bits & ((1 << instance.width)-1)
            bits >>= instance.width
            if not all((mask >> sym) & 1 for sym, mask in zip(instance.table[word], masks)):
                accepted = False
                break
        if not accepted:
            continue
        for j in test.clauses:
            c = instance.clauses[j]
            if not any((bits >> i & 1) == (literal > 0) for i, literal in enumerate(c)):
                accepted = False
                break
            bits >>= 3
        else:
            return True
    return False
