"""The Boolean oracle and exact small-tree compiler for a *given* cover.

A conjunction (mask, word) accepts x iff x & mask == word. Raw bits
are numbered from the least significant. For a pair i < j, outcome
zero chooses i and outcome one chooses j. A concrete tree is a bit
or (query, left subtree, right subtree). Size counts occurrences.
"""
from itertools import combinations


def bits(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def run(tree, x):
    while isinstance(tree, tuple):
        tree = tree[1 + ((x >> tree[0]) & 1)]
    return tree


def size(tree):
    return 1 if isinstance(tree, int) else size(tree[1]) + size(tree[2])


def subset_count(dim, mask, word, bound):
    """Number of accepted strings strictly below bound in numeric order."""
    if bound == 1 << dim:
        return 1 << (dim - mask.bit_count())
    if not 0 <= bound < 1 << dim:
        raise ValueError("invalid cutoff")
    total = 0
    for i in range(dim-1, -1, -1):
        bit = 1 << i
        if bound & bit and not word & bit:
            total += 1 << (i - (mask & (bit-1)).bit_count())
        if mask & bit and (word ^ bound) & bit:
            break
    return total


def intersection(terms):
    mask = word = 0
    for m, x in terms:
        if (x ^ word) & m & mask:
            return None
        mask |= m
        word |= x
    return mask, word


def extend(prefix, rest):
    """Return the disjunction as an ordinary tree."""
    if isinstance(prefix, int):
        return 1 if prefix else rest
    return prefix[0], extend(prefix[1], rest), extend(prefix[2], rest)


def test(mask, word):
    tree = 1
    for i in bits(mask):
        tree = (i, 0, tree) if word & (1 << i) else (i, tree, 0)
    return tree


def threshold(dim, bound):
    if not 0 <= bound <= 1 << dim:
        raise ValueError("bad threshold")
    if bound in (0, 1 << dim):
        return int(bound != 0)
    tree = 0
    for i in range(dim):
        tree = (i, 1, tree) if bound >> i & 1 else (i, tree, 0)
    return tree


class Oracle:
    def __init__(self, cover, cluster, width=None):
        if (not cover.members or not all(cover.members) or cluster < 1
                or not cover.rows):
            raise ValueError("handle empty universe and uncovered elements first")
        count = len(cover.members)
        self.b = (32 * count - 1).bit_length() if width is None else width
        if self.b < 1 or count > 1 << self.b:
            raise ValueError("element names do not fit")
        self.cover, self.cluster = cover, cluster
        self.p = (cover.rows + cluster - 1) // cluster
        self.offset = cover.rows * self.b
        self.pairs = tuple((i, j) for i in range(cover.rows)
                           for j in range(i+1, min((i//cluster+1)*cluster, cover.rows)))
        self.index = {pair: self.offset+i for i, pair in enumerate(self.pairs)}
        self.dim = self.offset + len(self.pairs)
        self.ids = (1 << self.b) - 1
        self.terms = tuple(self.event(e) for e in range(count))
        self.width = max(mask.bit_count() for mask, _ in self.terms)

    def event(self, e):
        members = self.cover.members[e]
        mask = word = 0
        for i in members:
            mask |= self.ids << (i * self.b)
            word |= e << (i * self.b)
        for (i, j), t in self.index.items():
            if (i in members) != (j in members):
                mask |= 1 << t
                word |= int(j in members) << t
        return mask, word

    def __call__(self, x):
        return int(any(x & m == a for m, a in self.terms))

    def balanced(self, x):
        """The XOR version ignores all padding above bit dim."""
        return self(x) ^ (x >> self.dim & 1)

    def direct(self, x):
        """Reference from incidence, independent of the compiled conjunctions."""
        pointers = tuple((x >> (r*self.b)) & self.ids for r in range(self.cover.rows))
        out = set()
        for e, members in enumerate(self.cover.members):
            if any(pointers[i] != e for i in members):
                continue
            if all(pair[1 - ((x >> (self.offset + t)) & 1)] not in members
                   or pair[(x >> (self.offset + t)) & 1] in members
                   for t, pair in enumerate(self.pairs)):
                out.add(e)
        return out

    def charge(self, mask, word=None):
        """When no word is given, charge both endpoints of an erased comparison."""
        if mask < 0 or mask >> self.dim:
            raise ValueError("invalid positions")
        rows = set()
        for bit in bits(mask):
            if bit < self.offset:
                rows.add(bit // self.b)
            else:
                pair = self.pairs[bit - self.offset]
                if word is None:
                    rows.update(pair)
                else:
                    rows.add(pair[1 - (word >> bit & 1)])
        return frozenset(rows)

    def witness(self, mask, word=None):
        """A forcing conjunction, or None if the charge already covers."""
        missed = self.cover.missed(self.charge(mask, word))
        if not missed:
            return None
        e = missed[0]
        m, a = self.terms[e]
        if (m & mask if word is None else (word ^ a) & m & mask):
            raise ArithmeticError("contradiction between charging and conjunction")
        return e, m, a

    def simultaneous(self):
        """All nonempty compatible intersections. More than p are impossible."""
        for t in range(1, min(self.p, len(self.terms)) + 1):
            for family in combinations(self.terms, t):
                cube = intersection(family)
                if cube is not None:
                    yield (1 if t % 2 else -1), cube

    def balanced_cut(self):
        """Initial interval to add, computed by exact integer inclusion-exclusion."""
        cubes = tuple(self.simultaneous())

        def positives(bound):
            return sum(sgn * subset_count(self.dim, m, a, bound)
                       for sgn, (m, a) in cubes)

        lo, hi = 0, 1 << self.dim
        target = hi // 2 - positives(hi)
        if target < 0:
            raise ValueError("too many positives")
        while lo < hi:
            mid = (lo + hi) // 2
            if mid - positives(mid) < target:
                lo = mid + 1
            else:
                hi = mid
        if lo - positives(lo) != target:
            raise ArithmeticError("unreachable balanced mass")
        return lo

    def compile(self, selection, cutoff=0):
        """Exponential in the YES budget. A semantic witness for finite checks."""
        selected = tuple(sorted(set(selection)))
        if any(i not in range(self.cover.rows) for i in selected) or self.cover.missed(selected):
            raise ValueError("not a cover")

        return self.compile_selection(selected, cutoff)

    def compile_selection(self, selection, cutoff=0):
        """Report a success only if met by the selected rows, or below cutoff."""
        selected = tuple(sorted(set(selection)))
        if any(i not in range(self.cover.rows) for i in selected):
            raise ValueError("unknown row")

        def pointer(i, j=0, value=0):
            if j == self.b:
                if value >= len(self.terms) or i not in self.cover.members[value]:
                    return 0
                return test(*self.terms[value])
            return (i*self.b + j, pointer(i, j+1, value),
                    pointer(i, j+1, value + (1 << j)))

        def duel(rows):
            for a, b in zip(rows, rows[1:]):
                if a // self.cluster == b // self.cluster:
                    return (self.index[a, b], duel(tuple(v for v in rows if v != b)),
                            duel(tuple(v for v in rows if v != a)))
            result = 0
            for i in reversed(rows):
                result = extend(pointer(i), result)
            return result

        return extend(threshold(self.dim, cutoff), duel(selected))
