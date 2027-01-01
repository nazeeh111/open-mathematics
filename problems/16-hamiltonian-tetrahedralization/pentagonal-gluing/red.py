"""Red openings and shared strip tables for the pentagon theorem."""

from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, product
import check as forest
from disks import Patch
from tracks import (COLUMN, CUT, GAP, ID, J, L, P, RICH, SIX, TRI, W, X,
                    bridge, glue, indices, minima, multiply, offer, pack,
                    planar, subset, unpack)


F = frozenset(planar("01234")) - {""}
FLAGS = (0, 1)
assert len(F) == 20 and len(SIX) == 51


def flags(force):
    return (1,) if force else FLAGS


def frame(m, i, j):
    return multiply(multiply(COLUMN[i], m), COLUMN[j])


def unclosed(n):
    """Simultaneous test for a pure strip, without its two end triangles."""
    patch = Patch((n,), "strip")
    assert patch.table() == unpack(forest.pure(n))
    options = patch.alternatives(2)
    hits = {w: patch.hits(options[w]) for w in SIX[1:]}
    queue = [frozenset()]
    seen = set(queue)
    masks = set()
    for d in queue:
        served = {w for w, choices in hits.items()
                  if not choices or any(not (opt & d) for opt in options[w])}
        masks.add(pack(served))
        for w in sorted(served):
            for hit in hits[w]:
                union = d | hit
                if union not in seen:
                    seen.add(union)
                    if patch.possible(union):
                        queue.append(union)
    return minima(masks)


def prefixes(children):
    """Inclusion-minimal lower bounds at each prefix state."""
    letters = [(J, 1, True, 0), (RICH, 1, False, 2)]
    letters += [(m, 2, False, 1) for m in children]
    starts = [(m, (n, leaf, leaf, h)) for m, n, leaf, h in letters]
    rows, queue = defaultdict(list), []

    def insert(m, state):
        if offer(rows[state], m):
            queue.append((m, state))

    def extensions(m, state):
        n, left, right, h = state
        for column in COLUMN:
            u = multiply(m, column)
            for v, cost, leaf, step in letters:
                if column == ID and right and leaf:
                    continue
                yield multiply(u, v), (min(3, n + cost), left, leaf, min(2, h + step))

    for start in starts:
        insert(*start)
    for m, key in queue:
        if m in rows[key]:
            for new in extensions(m, key):
                insert(*new)

    checks = 0
    for m, key in starts:
        assert any(subset(x, m) for x in rows[key])
    for key, row in rows.items():
        for m in row:
            for v, new in extensions(m, key):
                assert any(subset(x, v) for x in rows[new])
                checks += 1
    assert sum(map(len, rows.values())) == 799
    print("Prefix entries 799. Starts", len(starts), "extensions", checks, flush=True)
    return rows


@cache
def mixed_join(v, k):
    return glue("ABCDE", ("pABqvC", unpack(v)), ("qrvwD", W), ("rpwE", X[k]))


def elementary(rows, pure):
    counts = Counter()
    for i, j, k in product(FLAGS, repeat=3):
        assert glue("ABCDE", ("pqAa", X[i]), ("qvarB", W), ("vwrb", X[j]),
                    ("whbcC", W), ("hdcD", X[k]), ("pdE", TRI)) == F
        counts["R"] += 1
        for ell, y in product(FLAGS, (L, W)):
            assert glue("ABCDE", ("pqAa", X[i]), ("qvarB", W), ("vwrb", X[j]),
                        ("whbcC", y), ("hdce", X[k]), ("duetD", W),
                        ("uptE", X[ell])) == F
            counts["RR"] += 1

    def test(m, left):
        for i, j, k in product(flags(left), FLAGS, FLAGS):
            assert mixed_join(frame(m, i, j), k) == F
            counts["BR"] += 1

    for (n, left, _, h), row in rows.items():
        if h and n == 3:
            for m in row:
                test(m, left)
    for n, row in pure.items():
        if n >= 3:
            for m in row:
                test(m, True)
    print("Direct tests", dict(counts), flush=True)


@cache
def single(m, omitted=False):
    tri = GAP if omitted else TRI
    return glue("ABCDE", ("pABqDC", unpack(m)), ("pqE", tri))


@cache
def double(m, n, omitted=False):
    tri = GAP if omitted else TRI
    return glue("ABCDE", ("pABqvr", unpack(m)), ("qvspED", unpack(n)), ("rsC", tri))


def failures(left, right):
    """Exactly which pairs of framed masks fail each request?"""
    masks = list(right)
    all_right = (1 << len(masks)) - 1
    visible = [0] * len(SIX)
    for j, v in enumerate(masks):
        for b in indices(v):
            visible[b] |= 1 << j
    # For each request and each single matching of the first strip,
    # mark all masks on the right that contain a compatible matching.
    partners = {w: [0] * len(SIX) for w in F}
    for a, b in product(range(len(SIX)), repeat=2):
        for w in double(1 << a, 1 << b):
            partners[w][a] |= visible[b]
    for m in left:
        for w, row in partners.items():
            seen = 0
            for a in indices(m):
                seen |= row[a]
            missing = all_right ^ seen
            while missing:
                bit = missing & -missing
                yield m, masks[bit.bit_length() - 1], w
                missing ^= bit


# A strip descriptor is (outer-to-inner list of contexts, hidden label).
# A pure end appears as an integer length and has no hidden label.
# None instead of a descriptor denotes a row with h=2, never deficient.
def strips(rows, pure, labels):
    for (n, first, last, h), row in rows.items():
        if h == 2 and n >= 2:
            for m in row:
                yield (m, n, first, last, None)
    for n, row in pure.items():
        for m in row:
            yield (m, n, True, True, (((n,), None),))
    for z in labels:
        for a, b in product(forest.SIDES, repeat=2):
            m = forest.surround(a, z, b)
            n = 2 + a[0] + b[0]
            shapes = tuple(((v,), z) for v in forest.expand((a, b)))
            yield (m, n, bool(a[0]), bool(b[0]), shapes)


def roots(rows, pure, labels):
    """Retain every shape behind every failing pair of masks."""
    left, right = defaultdict(list), defaultdict(list)
    one, two = defaultdict(set), defaultdict(set)
    deficient = 0
    for m, n, first, last, shapes in strips(rows, pure, labels):
        for i, j in product(flags(first), FLAGS):
            v = frame(m, i, j)
            left[v].append((i, j, shapes))
            if n >= 3 and (not last or j):
                need = F - single(v)
                if need:
                    assert shapes is not None
                    deficient += 1
                    for a in shapes:
                        one[i, j, 0, a, None].update(need)
        for k in flags(last):
            right[multiply(m, COLUMN[k])].append((k, shapes))
    missed = 0
    for v, u, w in failures(left, right):
        missed += 1
        assert w not in double(v, u)
        for (i, j, aa), (k, bb) in product(left[v], right[u]):
            assert aa is not None and bb is not None
            for a, b in product(aa, bb):
                two[i, j, k, a, b].add(w)
    print("One strip: deficient records", deficient)
    print("Two strips: masks", len(left), len(right), "deficiencies", missed, flush=True)
    return one, two


class PentagonalPatch(Patch):
    """A pentagonal rim and one or two possibly incomplete exposed strips."""

    def __init__(self, i, j, k, a, b):
        self.faces = []
        self.protected, self.incomplete = set(), set()
        self.r = self.g = 0
        self.commands = []
        self.missing = 0
        self.i = self.column(i)
        self.left = self.strip(a, "u")
        self.j = self.column(j)
        if b is None:
            self.right = None
            self.rim = {"g0", "r0", "u0", self.red(), self.green()}
            self.triangle("p", "g0", self.green())
        else:
            middle = self.red()
            self.right = self.strip(b, "v")
            self.k = self.column(k)
            self.rim = {"g0", "r0", "u0", "v0", self.red()}
            self.triangle("u0", "v0", middle)
            # The first and last green site of the two-strip drawing coincide.
            last = self.green()
            self.faces = [tuple("g0" if s == last else s for s in f) for f in self.faces]
            if last in self.incomplete:
                self.incomplete.remove(last)
                self.incomplete.add("g0")
        assert len(self.rim) == 5
        assert all(len(set(f)) == 3 for f in self.faces)
        self.skip = not self.missing and not self.protected and self.g + (b is None) < 5
        if not self.skip:
            self.record_edges()

    def column(self, present):
        if not present:
            return None
        start = len(self.faces)
        self.segment(None, "P")
        return start

    def strip(self, descriptor, prefix):
        # The forest routine indexes faces globally and uses local names x0,
        # x1, ... for centers. Preserve the indices and distinguish the centers.
        start = len(self.faces)
        part = Patch.__new__(Patch)
        part.chain, part.hole = descriptor
        part.faces, part.protected = self.faces, self.protected
        part.r, part.g = self.r, self.g
        part.commands, part.incomplete = [], set()
        part.build(0, "strip")
        self.r, self.g = part.r, part.g
        self.missing += part.hole is not None

        def rename(s):
            return prefix + s[1:] if s.startswith("x") else s

        for f in range(start, len(self.faces)):
            self.faces[f] = tuple(map(rename, self.faces[f]))
        self.incomplete.update(map(rename, part.incomplete))
        return part

    @staticmethod
    def framed_column(offset, omitted):
        if offset is None:
            return ID
        if offset in omitted:
            return CUT["T"]
        if offset + 1 in omitted:
            return CUT["S"]
        return P

    def table(self, omitted=()):
        i = self.framed_column(self.i, omitted)
        j = self.framed_column(self.j, omitted)
        m = multiply(multiply(i, pack(self.left.table(omitted))), j)
        last = len(self.faces) - 1 in omitted
        if self.right is None:
            return single(m, last)
        k = self.framed_column(self.k, omitted)
        n = multiply(pack(self.right.table(omitted)), k)
        return double(m, n, last)

    def record_edges(self):
        # A double opening can leave just the triangle at the common red
        # site exposed. In that case there is no tested edge at all.
        incidence = defaultdict(set)
        counts = Counter()
        self.available = sorted(set(range(len(self.faces))) - self.protected)
        for i, f in enumerate(self.faces):
            counts.update(f)
            if i in self.protected:
                self.incomplete.update(f)
            for side in combinations(sorted(f), 2):
                incidence[side].add(i)
        assert all(len(t) <= 2 for t in incidence.values())
        self.edges = {e: t for e, t in incidence.items()
                      if len(t) == 2 and not t & self.protected}
        self.adjacent = set(map(frozenset, self.edges.values()))
        self.bound = {u: n - 3 for u, n in counts.items()
                      if u not in self.incomplete | self.rim}
        assert min(self.bound.values(), default=2) >= 2
        self.memo = {}


def expose(records, back, initial, limit):
    active = set()
    levels = []

    @cache
    def previous(z):
        out = []
        if z in initial:
            out.append((initial[z], None))
        for context, v in back.get(z, ()):
            out.extend((shape, v) for shape in forest.expand(context))
        assert out
        return out

    for level in range(1, limit + 1):
        following = defaultdict(set)
        requests = skipped = second = more = 0
        for rule, need in records.items():
            requests += len(need)
            patch = PentagonalPatch(*rule)
            if patch.skip:
                skipped += 1
                continue
            alts = patch.alternatives(1, need)
            want = {w for w in need if patch.hits(alts[w])}
            if not want:
                continue
            second += len(want)
            alts = patch.alternatives(2, want)
            want = {w for w in want if patch.hits(alts[w])}
            if not want:
                continue
            more += 1
            candidates = [(len(previous(rule[t][1])), t)
                          for t in (3, 4) if rule[t] and rule[t][1] is not None]
            assert candidates and level < limit, (level, rule, want)
            _, t = min(candidates)
            chain, z = rule[t]
            active.add(z)
            for step, v in previous(z):
                new = (chain + (step,), v)
                following[rule[:t] + (new,) + rule[t + 1:]].update(want)
        levels.append((len(records), requests, skipped, second, more))
        print("Level", level, levels[-1], flush=True)
        records = following
        if not records:
            break
    assert not records
    return active


def red(rows, pure, labels, back, initial):
    elementary(rows, pure)
    single_records, double_records = roots(rows, pure, labels)
    print("Shape counts are visits, requests, excluded, needing pairs, continuing.")
    a = expose(single_records, back, initial, 5)
    b = expose(double_records, back, initial, 4)
    print("Exposed child labels", len(a), len(b), "union", len(a | b), flush=True)
    assert (len(a), len(b), len(a | b)) == (266, 78, 276)
    return a | b
