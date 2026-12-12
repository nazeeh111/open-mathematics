"""Finite construction for 'Uniform proper learning and gap constraint satisfaction'.

Coordinates and Boolean words use least-significant-index first. A term's
incidence tuple lists required rows. For the small tests, all parameters,
including the strength of the row table, can be set independently. The
asymptotic choices are in scale(). Standard library, Python 3.10+.
"""

from dataclasses import dataclass
from itertools import combinations, product
from math import isqrt, prod
from typing import Callable, Iterable


def ceil_div(x: int, y: int) -> int:
    if y > 0 and y & (y - 1) == 0:
        return (x + y - 1) >> (y.bit_length()-1)
    return (x + y - 1) // y


def bits(mask: int):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b


def scatter(value: int, places: Iterable[int]) -> int:
    return sum(((value >> i) & 1) << j for i, j in enumerate(places))


@dataclass(frozen=True)
class RowCode:
    length: int
    strength: int
    colors: int
    table: tuple[int, ...]
    canonical: tuple[int, ...]

    def __post_init__(self):
        if not 0 <= self.strength <= self.length or self.colors < 1:
            raise ValueError("invalid row parameters")
        if len(self.table) != 1 << self.length or len(self.canonical) != self.colors:
            raise ValueError("incorrect table size")
        if any(not 0 <= c < self.colors for c in self.table):
            raise ValueError("invalid color")
        for color, word in enumerate(self.canonical):
            if not 0 <= word < len(self.table) or self.table[word] != color:
                raise ValueError("invalid representative")

    def extend(self, color: int, mask: int, values: int) -> int | None:
        """Return a compatible word, preferring the designated representative."""
        want = values & mask
        w = self.canonical[color]
        if w & mask == want:
            return w
        return next((x for x, c in enumerate(self.table)
                     if c == color and x & mask == want), None)

    def check(self) -> int:
        """Independently check every face up to the promised strength."""
        total = 0
        for d in range(self.strength + 1):
            for coords in combinations(range(self.length), d):
                mask = sum(1 << i for i in coords)
                observed = {(x & mask, c) for x, c in enumerate(self.table)}
                expected = (1 << d) * self.colors
                if len(observed) != expected:
                    raise ValueError("missing color on a face")
                total += expected
        return total


def row_code(b: int) -> RowCode:
    """Reserve a fresh word for each (b-subset, assignment, color)."""
    if b < 1:
        raise ValueError("positive strength required")
    r, q = 8 * b, 1 << b
    table = [-1] * (1 << r)
    for coords in combinations(range(r), b):
        free = tuple(i for i in range(r) if i not in coords)
        for assignment in range(q):
            fixed = scatter(assignment, coords)
            next_free = 0
            for color in range(q):
                while True:
                    if next_free == 1 << len(free):
                        raise AssertionError("reservation bound violated")
                    w = fixed | scatter(next_free, free)
                    next_free += 1
                    if table[w] == -1:
                        table[w] = color
                        break
    table = tuple(max(c, 0) for c in table)
    return RowCode(r, b, q, table, tuple(table.index(c) for c in range(q)))


@dataclass(frozen=True)
class Edge:
    """Predicate R on two distinct vertices. Bit a*q+b is R(a,b)."""
    u: int
    v: int
    relation: int

    def accepts(self, q: int, a: int, b: int) -> bool:
        return bool((self.relation >> (a*q+b)) & 1)


@dataclass(frozen=True)
class CSP:
    n: int
    q: int
    edges: tuple[Edge, ...]

    def __post_init__(self):
        if self.n < 2 or self.q < 2 or not self.edges:
            raise ValueError("at least two vertices, two labels and one edge")
        for e in self.edges:
            if e.u == e.v or not (0 <= e.u < self.n and 0 <= e.v < self.n):
                raise ValueError("expected distinct endpoints")
            if not 0 <= e.relation < (1 << (self.q**2)):
                raise ValueError("relation out of range")

    def score(self, labels: tuple[int, ...]) -> int:
        return sum(e.accepts(self.q, labels[e.u], labels[e.v]) for e in self.edges)


@dataclass(frozen=True)
class Clones:
    blocks: tuple[tuple[int, ...], ...]
    owner: tuple[int, ...]

    def repeat(self, labels: tuple[int, ...]) -> tuple[int, ...]:
        return tuple(labels[v] for v in self.owner)


def clone_layout(csp: CSP) -> Clones:
    degree = [0] * csp.n
    for e in csp.edges:
        degree[e.u] += 1
        degree[e.v] += 1
    children = []
    owner = []
    for v, d in enumerate(degree):
        count = max(1, ceil_div(csp.n * d, len(csp.edges)))
        children.append(tuple(range(len(owner), len(owner)+count)))
        owner.extend([v] * count)
    return Clones(tuple(children), tuple(owner))


class DrawFailure(Exception):
    """The rejection sampler reached its explicit time cap."""


def capped_draw(size: int, attempts: int, getbits: Callable[[int], int]) -> int:
    if size < 1:
        raise ValueError("empty range")
    for _ in range(attempts):
        z = getbits((size-1).bit_length())
        if z < size:
            return z
    raise DrawFailure()


def sample(csp: CSP, copies: Clones, m: int, getbits: Callable[[int], int]) -> CSP:
    attempts = (72*m-1).bit_length()

    def pick(items):
        return items[capped_draw(len(items), attempts, getbits)]

    out = []
    for _ in range(m):
        e = pick(csp.edges)
        out.append(Edge(pick(copies.blocks[e.u]), pick(copies.blocks[e.v]), e.relation))
    return CSP(len(copies.owner), csp.q, tuple(out))


def draw_count(csp: CSP, copies: Clones, m: int) -> int:
    """Count all ideal samples, including unused independent copy choices."""
    if m <= 0:
        raise ValueError("positive sample size required")
    return (len(csp.edges) * prod(map(len, copies.blocks)))**m


def indexed_sample(csp: CSP, copies: Clones, m: int, getbits: Callable[[int], int]) -> CSP:
    """Use one fixed-length fair seed and a mixed-radix sample index.

    Start with a uniform integer below a power of two at least 24 times
    the number of ideal samples. Reducing modulo that number increases the
    probability of any event by a factor at most 25/24.
    """
    total = draw_count(csp, copies, m)
    length = (24*total-1).bit_length()
    seed = getbits(length)
    if not 0 <= seed < 1 << length:
        raise ValueError("seed outside the requested bit range")
    index = seed % total
    out = []
    for _ in range(m):
        index, j = divmod(index, len(csp.edges))
        edge = csp.edges[j]
        vertex = []
        for block in copies.blocks:
            index, local = divmod(index, len(block))
            vertex.append(block[local])
        out.append(Edge(vertex[edge.u], vertex[edge.v], edge.relation))
    assert index == 0
    return CSP(len(copies.owner), csp.q, tuple(out))


@dataclass(frozen=True)
class GroupCover:
    # Rows are (group number, label tuple in increasing vertex order).
    rows: tuple[tuple[int, tuple[int, ...]], ...]
    # Terms are (sample index, mask P, mask Q). Keep duplicate samples.
    names: tuple[tuple[int, int, int], ...]
    incidence: tuple[tuple[int, ...], ...]
    group_size: int

    def witness(self, labels: tuple[int, ...]) -> tuple[int, ...]:
        h = self.group_size
        return tuple(i for i, (g, w) in enumerate(self.rows)
                     if labels[g*h:(g+1)*h] == w)

    def missing(self, rows) -> tuple[int, ...]:
        chosen = set(rows)
        return tuple(j for j, e in enumerate(self.incidence) if chosen.isdisjoint(e))


def make_cover(csp: CSP, h: int) -> GroupCover:
    """Materialize the bad rectangles. No satisfying assignment is an input."""
    if h < 1:
        raise ValueError("empty group")
    q = csp.q
    rows = []
    groups = []
    for g in range(ceil_div(csp.n, h)):
        start = len(rows)
        rows.extend((g, w) for w in product(range(q), repeat=min(h, csp.n-g*h)))
        groups.append(tuple(range(start, len(rows))))
    names, incidence = [], []
    for j, edge in enumerate(csp.edges):
        gu, iu = divmod(edge.u, h)
        gv, iv = divmod(edge.v, h)
        for p, t in product(range(1 << q), repeat=2):
            if any(edge.accepts(q, a, b) for a in bits(p) for b in bits(t)):
                continue
            hit = {i for i in groups[gu] if not (p >> rows[i][1][iu]) & 1}
            hit.update(i for i in groups[gv] if not (t >> rows[i][1][iv]) & 1)
            names.append((j, p, t))
            incidence.append(tuple(sorted(hit)))
    return GroupCover(tuple(rows), tuple(names), tuple(incidence), h)


@dataclass(frozen=True)
class Term:
    # (row, local color). The remaining coordinates are literal tests.
    rows: tuple[tuple[int, int], ...]
    fixed: int
    ones: int
    support: int


class Target:
    """A total Boolean oracle. It stores no cover or CSP solution.

    list_limit=L uses all (row, color) slots, including empty ones.
    With list_limit=None, reuse one singleton list per event. This compact
    special case is useful for exhaustive regression tests on a tiny cube.
    """

    def __init__(self, nrows: int, incidence: tuple[tuple[int, ...], ...],
                 code: RowCode, exceptions: int, cluster: int, guards: int,
                 list_limit: int | None = None, *, bucket_size: int = 1,
                 bucket_group: int = 1):
        if min(nrows, exceptions, guards) < 0 or cluster <= 0 or not incidence:
            raise ValueError("invalid instance")
        if list_limit is not None and list_limit < 1:
            raise ValueError("positive list capacity required")
        if bucket_size < 1 or bucket_group < 1:
            raise ValueError("positive bucket parameters required")
        self.nrows, self.code = nrows, code
        self.h, self.cluster, self.guards = exceptions, cluster, guards
        self.row_mask = (1 << code.length) - 1
        m = len(incidence)
        by_row = [[] for _ in range(nrows)]
        for j, members in enumerate(incidence):
            if len(set(members)) != len(members) or any(i < 0 or i >= nrows for i in members):
                raise ValueError("invalid or repeated row")
            for i in members:
                by_row[i].append(j)
        limit = list_limit or 1
        if any(len(js) > code.colors * limit for js in by_row):
            raise ValueError("too many events for the row lists")
        if list_limit is None:
            self.lists = tuple((j,) for j in range(m))
            self.offers = tuple(tuple(js) for js in by_row)
        else:
            self.lists = tuple(tuple(js[c*limit:(c+1)*limit])
                               for js in by_row for c in range(code.colors))
            self.offers = tuple(tuple(i*code.colors+c for c in range(code.colors))
                                for i in range(nrows))
        colors = [{j: pos // limit for pos, j in enumerate(js)} for js in by_row]
        first = nrows * code.length
        private = [(1 << guards) - 1 << (first + guards*j) for j in range(m)]
        fixed = private.copy()
        ones = private.copy()
        self.pair = {}
        next_bit = first + m * guards
        slots = len(self.lists)
        for start in range(0, slots, cluster):
            for i, j in combinations(range(start, min(start+cluster, slots)), 2):
                self.pair[i, j] = next_bit  # 0 selects i, 1 selects j
                # In the intersection either winner retains the term.
                left, right = set(self.lists[i]), set(self.lists[j])
                for event in left - right:
                    fixed[event] |= 1 << next_bit
                for event in right - left:
                    fixed[event] |= 1 << next_bit
                    ones[event] |= 1 << next_bit
                next_bit += 1
        # The optional second layer compares whole buckets of events.
        # For singleton groups it consumes no bits.
        self.bucket_size, self.bucket_group = bucket_size, bucket_group
        count = ceil_div(m, bucket_size)
        required, selected = [0]*count, [0]*count
        self.bucket_pair = {}
        for start in range(0, count, bucket_group):
            for i, j in combinations(range(start, min(start+bucket_group, count)), 2):
                self.bucket_pair[i, j] = next_bit
                required[i] |= 1 << next_bit
                required[j] |= 1 << next_bit
                selected[j] |= 1 << next_bit
                next_bit += 1
        self.bucket_bits, self.bucket_wins = tuple(required), tuple(selected)
        self.n = next_bit
        terms = []
        for j, group in enumerate(incidence):
            fixed[j] |= required[j // bucket_size]
            ones[j] |= selected[j // bucket_size]
            cells = []
            supp = fixed[j]
            for i in group:
                cells.append((i, colors[i][j]))
                supp |= self.row_mask << (i * code.length)
            terms.append(Term(tuple(cells), fixed[j], ones[j], supp))
        self.terms = tuple(terms)
        self.W = max(t.support.bit_count() for t in self.terms)

    def row(self, x: int, i: int) -> int:
        return (x >> (i * self.code.length)) & self.row_mask

    def success(self, j: int, x: int) -> bool:
        term = self.terms[j]
        if x & term.fixed != term.ones:
            return False
        changes = 0
        for i, c in term.rows:
            w = self.row(x, i)
            if self.code.table[w] != c:
                return False
            changes += w != self.code.canonical[c]
        return changes <= self.h

    def __call__(self, x: int) -> int:
        if x < 0 or x.bit_length() > self.n:
            raise ValueError("outside cube")
        return int(any(self.success(j, x) for j in range(len(self.terms))))

    def completion(self, j: int, mask: int, values: int) -> int | None:
        """A positive extension via term j, or None iff it is impossible."""
        t = self.terms[j]
        if (values ^ t.ones) & t.fixed & mask:
            return None
        out = (values & mask) | t.ones
        changes = 0
        for i, c in t.rows:
            w = self.code.extend(c, self.row(mask, i), self.row(values, i))
            if w is None:
                return None
            changes += w != self.code.canonical[c]
            if changes > self.h:
                return None
            out |= w << (i * self.code.length)
        return out

    def zero_certificate(self, mask: int, values: int) -> bool:
        if mask < 0 or mask.bit_length() > self.n or values < 0 or values & ~mask:
            return False
        return all(self.completion(j, mask, values) is None
                   for j in range(len(self.terms)))

    def force_one(self, mask: int, values: int) -> tuple[int, int, int] | None:
        """NO construction. Return (j, add_mask, add_values) forcing a one.

        The code's strength must have been verified. Failure to find a term
        is allowed outside the quantitative promises.
        """
        load = [self.row(mask, i).bit_count() for i in range(self.nrows)]
        for j, t in enumerate(self.terms):
            if mask & t.fixed or any(load[i] >= self.code.strength for i, _ in t.rows):
                continue
            if sum(load[i] > 0 for i, _ in t.rows) > self.h:
                continue
            x = self.completion(j, mask, values)
            if x is None:
                raise AssertionError("row code failed to extend a pinning")
            extra = t.support & ~mask
            return j, extra, x & extra
        return None

    def words(self, j: int):
        """Local accepting words, zero outside the support. Enumerate by exceptions."""
        t = self.terms[j]
        base = t.ones
        alts = []
        for i, c in t.rows:
            canonical = self.code.canonical[c]
            base |= canonical << (i * self.code.length)
            alts.append(tuple((w ^ canonical) << (i * self.code.length)
                              for w, color in enumerate(self.code.table)
                              if color == c and w != canonical))
        for k in range(min(self.h, len(t.rows)) + 1):
            for chosen in combinations(alts, k):
                for flips in product(*chosen):
                    yield base ^ sum(flips)

    def compile_cover(self, cover: Iterable[int], node_cap: int = 1_000_000,
                      *, parity: bool = False, after_slots=None):
        """Materialize the ordinary YES tree on small fixtures.

        The caller supplies the witness here only. The reduction never needs
        it for membership simulation or for checking a learner's answer.
        """
        cover = tuple(sorted(set(cover)))
        if any(not 0 <= i < self.nrows for i in cover):
            raise ValueError("unknown row")
        if any(all(i not in cover for i, _ in t.rows) for t in self.terms):
            raise ValueError("not a cover")
        budget = node_cap

        def branch(bit, left, right):
            nonlocal budget
            if budget <= 0:
                raise OverflowError("finite fixture cap")
            budget -= 1
            return Branch(bit, left, right)

        def verify(rest, state=0):
            if not rest:
                return state
            j, *tail = rest
            coords = tuple(bits(self.terms[j].support))
            # Share the negative continuation in memory. leaves() and walk()
            # count its separate occurrences after unfolding.
            failure = verify(tail, state)
            success = verify(tail, 1-state) if parity else 1

            def trie(ws, depth):
                if not ws:
                    return failure
                if depth == len(coords):
                    return success
                i = coords[depth]
                zero = tuple(w for w in ws if not w & (1 << i))
                one = tuple(w for w in ws if w & (1 << i))
                return branch(i, trie(zero, depth+1), trie(one, depth+1))
            return trie(tuple(self.words(j)), 0)

        def eliminate(candidates):
            for a, b in zip(candidates, candidates[1:]):
                if a // self.cluster == b // self.cluster:
                    return branch(self.pair[a, b],
                                  eliminate(tuple(c for c in candidates if c != b)),
                                  eliminate(tuple(c for c in candidates if c != a)))
            left = sorted({j for a in candidates for j in self.lists[a]})
            if after_slots is not None:
                return after_slots(left, branch)
            return verify(left)

        coords = tuple(i*self.code.length+j for i in cover for j in range(self.code.length))

        def propose(depth, x):
            if depth == len(coords):
                candidates = set()
                for i in cover:
                    c = self.code.table[self.row(x, i)]
                    if c < len(self.offers[i]) and self.lists[self.offers[i][c]]:
                        candidates.add(self.offers[i][c])
                return eliminate(tuple(sorted(candidates)))
            i = coords[depth]
            return branch(i, propose(depth+1, x), propose(depth+1, x | (1 << i)))
        return propose(0, 0)


@dataclass(frozen=True)
class Branch:
    bit: int
    zero: 'int | Branch'
    one: 'int | Branch'


def evaluate(t, x: int) -> int:
    while isinstance(t, Branch):
        t = t.one if x & (1 << t.bit) else t.zero
    return t


def leaves(t) -> int:
    return 1 if isinstance(t, int) else leaves(t.zero) + leaves(t.one)


def walk(t, n: int):
    """Yield exactly the consistent leaves. Each triple is mask, values, label."""
    pending = [(t, 0, 0)]
    while pending:
        tree, mask, val = pending.pop()
        if type(tree) is int and tree in (0, 1):
            yield mask, val, tree
            continue
        if not isinstance(tree, Branch) or type(tree.bit) is not int or not 0 <= tree.bit < n:
            raise ValueError("invalid decision tree")
        bit = 1 << tree.bit
        if mask & bit:
            pending.append((tree.one if val & bit else tree.zero, mask, val))
        else:
            pending.append((tree.one, mask | bit, val | bit))
            pending.append((tree.zero, mask | bit, val))


def extract(target: Target, tree, depth: int):
    """A checkable shallow zero certificate, even for repeated tests."""
    for mask, val, y in walk(tree, target.n):
        if y == 0 and mask.bit_count() <= depth and target.zero_certificate(mask, val):
            return mask, val
    return None


@dataclass(frozen=True)
class Scale:
    """A finite size bound. All powers are represented by their exponents."""
    h: int
    k: int
    b: int
    B: int
    W: int
    D: int
    log_s: int
    log_inverse_error: int


def scale(n: int, q: int, A: int) -> Scale:
    """Parameters for the main, unpadded reduction, without float rounding."""
    if q < 2 or n < q**4 or A < 1:
        raise ValueError("use exhaustive search below the asymptotic range")
    if q & (q-1) == 0:
        h = (n.bit_length()-1) // (4*(q.bit_length()-1))
    else:
        h, hi = 0, n.bit_length()//4 + 1
        while h+1 < hi:
            mid = (h+hi)//2
            if q**(4*mid) <= n:
                h = mid
            else:
                hi = mid
    k = ceil_div(3*n, h)
    # Fixed for each alphabet and time exponent. 2^b >= 64*A*b*4^(q+1).
    b = 2 * (8 + 2*q + (A-1).bit_length())
    if n & (n-1) == 0 and n.bit_length() % 2:
        B = 1 << (n.bit_length()//2)
    else:
        B = isqrt(n-1)+1
    W = (8*b+B)*2*q**h + B
    return Scale(h, k, b, B, W, A*k*b, 10*k*b, W+4)


def finite_margins(n: int, q: int, c: int, C: int) -> dict[str, bool]:
    """Sufficient integer checks for a large-N witness, using worst-case counts.

    c is an integer bounding the learner with (n_raw+s+1/e)^c.
    C is the number of sampled edges per original vertex. For the
    sampler take delta = 1/(32*(128*A)^2), the largest allowed threshold.
    """
    if c < 1 or C < 1:
        raise ValueError("positive exponents and sampling rate required")
    A = 32*(c+1)
    inverse_delta = 32*(128*A)**2
    p = scale(n, q, A)
    m = C*n
    M = 4**q*m
    width = 2*q**p.h
    degree = 4**q*4*C*p.h
    limit = m // (8*p.D)
    rows = (p.k << (p.h*(q.bit_length()-1))) if q & (q-1) == 0 else p.k*q**p.h
    slots = rows * (1 << p.b)
    groups = ceil_div(slots, p.B)
    # log2(1+WF) <= 1+ceil(log2 W)+h*ceil(log2(1+width*2^(8b))).
    log_trie = 1 + (p.W-1).bit_length() + p.h*(width.bit_length()+8*p.b)
    if p.B & (p.B-1) == 0:
        r = p.B.bit_length()-1
        bits_max = rows*8*p.b + (M << r) + ((slots << r)-slots)//2
    else:
        bits_max = rows*8*p.b + p.B*M + slots*(p.B-1)//2
    log_time = c * (2 + max((bits_max-1).bit_length(), p.log_s, p.log_inverse_error))
    return {
        # The integer moment bound gives at most 1/24 per union.
        # Truncating rejection sampling costs another 1/24.
        "incidence_tail": C % 4 == 0 and 4*(24*p.k-1).bit_length() <= C*p.h,
        "value_tail": (C % (4*inverse_delta) == 0 and
                       (3*n*(q-1).bit_length()+5)*4*inverse_delta <= m),
        "rows": p.k*p.h <= 4*n,
        "colors": degree <= limit * (1 << p.b),
        "rare": (8*M-1).bit_length() <= p.B,
        "trie_budget": 8*p.k*p.b + p.k + groups*limit*log_trie <= p.log_s,
        "remaining_terms": 1 <= limit and 8*p.D*limit <= m,
        "exception_budget": 4*p.D*degree <= m*p.h,
        "output": log_time+2 <= p.D,
    }


def lift(target: Target, n: int):
    """Balanced n-bit membership oracle. Low bits carry the raw instance."""
    if n <= target.n:
        raise ValueError("no space for balancing bit")
    raw_mask = (1 << target.n) - 1

    def query(y: int) -> int:
        if not 0 <= y < (1 << n):
            raise ValueError("outside padded cube")
        return target(y & raw_mask) ^ ((y >> target.n) & 1)

    return query


def extract_lifted(target: Target, n: int, tree, depth: int):
    """Inspect z=0 leaves. Do not fix the dummy bits to any one value."""
    if n <= target.n:
        raise ValueError("no space for balancing bit")
    z = 1 << target.n
    for mask, val, label in walk(tree, n):
        if label or val & z or (mask & ~z).bit_count() > depth:
            continue
        p, v = mask & (z-1), val & (z-1)
        if target.zero_certificate(p, v):
            return p, v
    return None


def within_budget(tree, n: int, limit: int) -> bool:
    """Check the complete syntax, even unreachable branches, counting copies."""
    if limit < 1:
        return False
    pending = [tree]
    remaining = limit-1
    while pending:
        t = pending.pop()
        if type(t) is int and t in (0, 1):
            continue
        if (type(t) is not Branch or type(t.bit) is not int
                or not 0 <= t.bit < n or not remaining):
            return False
        remaining -= 1
        pending.extend((t.zero, t.one))
    return True


def use_learner(target: Target, p: Scale, learn, *, balanced=True):
    """Apply the proof's extraction test to two time-bounded learner calls.

    Interface: learn(oracle, n, s, inverse_error) returns a finite, explicit
    Branch tree or None. This is a reduction, not a BLQT solver. The supplied
    callable must implement its own time cap and fresh randomness.
    None is a refusal or timeout. Off-promise failures cannot
    establish a result without a verified shallow zero certificate.
    """
    n = 2 << p.log_s if balanced else target.n
    s = n if balanced else 1 << p.log_s
    inv = n if balanced else 1 << p.log_inverse_error
    oracle = lift(target, n) if balanced else target
    for _ in range(2):
        tree = learn(oracle, n, s, inv)
        if p.D < 2 or not within_budget(tree, n, 1 << (p.D-2)):
            continue
        try:
            if balanced:
                result = extract_lifted(target, n, tree, p.D)
            else:
                result = extract(target, tree, p.D)
        except ValueError:
            continue
        if result is not None:
            return result
    return None


def validate_learner(target: Target, p: Scale, learn, getbits, exponent: int) -> bool:
    """Second test for s=n and error 1/n, with an n^exponent output cap.

    Supply a time-capped learner and independent fair bits for validation.
    For each trial the output is frozen before sampling n/16 fresh points.
    These are the balanced test parameters in the independent-validation
    proposition. The CSP promise and the sample event are used in the
    correctness proof only.
    """
    n = 2 << p.log_s
    if n < 16 or exponent < 1 or (p.log_s+1)*exponent+2 > p.D:
        raise ValueError("invalid validation clock")
    if p.log_s+1 <= target.W+10:
        raise ValueError("insufficient balanced error separation")
    oracle = lift(target, n)
    for _ in range(2):
        tree = learn(oracle, n, n, n)
        if not within_budget(tree, n, n**exponent):
            continue
        for _ in range(n//16):
            x = getbits(n)
            if oracle(x) != evaluate(tree, x):
                break
        else:
            return True
    return False


def sample_target(csp: CSP, c: int, C: int, getbits: Callable[[int], int]):
    """The public large-instance construction with the paper's main parameters.

    Uses the largest allowed soundness threshold for this clock. Returns
    (target, scale) or None if the sample exceeds the group incidence cap.
    For small sizes use the component functions and the explicit fixtures.
    Neither a satisfying labeling nor a cover is used.
    """
    if not all(finite_margins(csp.n, csp.q, c, C).values()):
        raise ValueError("outside the certified large-instance regime")
    p = scale(csp.n, csp.q, 32*(c+1))
    game = indexed_sample(csp, clone_layout(csp), C*csp.n, getbits)
    counts = [0] * ceil_div(game.n, p.h)
    for e in game.edges:
        for g in {e.u // p.h, e.v // p.h}:
            counts[g] += 1
    if max(counts) > 4*C*p.h:
        return None
    g = make_cover(game, p.h)
    target = Target(len(g.rows), g.incidence, row_code(p.b), p.h, p.B, p.B,
                    list_limit=len(game.edges)//(8*p.D))
    return target, p
