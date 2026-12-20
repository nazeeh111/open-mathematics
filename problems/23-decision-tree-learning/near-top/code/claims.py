"""Replay the compressed comparisons in the paper using exact integers.

The cyclic row tests use the stated 1/64 threshold. A separate small
routing example enumerates lies and checks preservation of truthful
error directories, without assuming any probability law on reports.
"""
from collections import Counter
from itertools import combinations, product
from random import Random
import json


def weight(bit):
    return 63 - 64*bit


def violation(seq):
    total = 0
    for n, b in enumerate(seq, 1):
        total += weight(b)
        if total > 0:
            return n
    return None


class Unary:
    def __init__(self, nums, width):
        self.w = width
        self.bits = [0] * (sum(nums) + len(nums))
        cursor = 0
        for j in nums:
            cursor += j
            self.bits[cursor] = 1
            cursor += 1
        self.rank = [0]
        for i in range(0, len(self.bits), width):
            self.rank.append(self.rank[-1]+sum(self.bits[i:i+width]))

    def partial(self, n):
        if n == 0:
            return 0
        assert 0 < n <= self.rank[-1]
        a, b = 0, len(self.rank)-1
        while b-a > 1:
            mid = (a+b)//2
            if self.rank[mid] < n:
                a = mid
            else:
                b = mid
        count = self.rank[a]
        for i in range(a*self.w, min((a+1)*self.w, len(self.bits))):
            count += self.bits[i]
            if count == n:
                return i+1-n
        raise AssertionError("missing terminator")


def combine(left, right):
    return left[0]+right[0], max(left[1], left[0]+right[1])


def summary(tape):
    v = (0, 0)
    for b in tape:
        v = combine(v, (weight(b), max(0, weight(b))))
    return v


class Tape:
    """Segment tree with leaves representing at most w bits."""
    def __init__(self, bits, w):
        self.bits = bits
        self.w = w
        self.width = 1 << ((len(bits)-1)//w).bit_length()
        self.totals = [(0, 0)] * (2*self.width)
        for i in range(self.width):
            self.totals[self.width+i] = summary(bits[i*w:(i+1)*w])
        for i in range(self.width-1, 0, -1):
            self.totals[i] = combine(self.totals[2*i], self.totals[2*i+1])

    def range_sum(self, lo, hi):
        assert 0 <= lo <= hi <= len(self.bits)
        def visit(v, first, last):
            if last <= lo or first >= hi:
                return 0, 0
            if lo <= first and last <= hi:
                return self.totals[v]
            if last-first == self.w:
                return summary(self.bits[max(first, lo):min(last, hi)])
            mid = (first+last)//2
            return combine(visit(2*v, first, mid), visit(2*v+1, mid, last))
        return visit(1, 0, self.width*self.w)

    def cyclic(self, bounds, start, length):
        lo, hi = bounds
        assert lo <= start < hi and 0 <= length <= hi-lo
        n = min(hi-start, length)
        return combine(self.range_sum(start, start+n), self.range_sum(lo, lo+length-n))


def cyclic_claim(rows, starts, w):
    """Build a gap-prefix claim of lows, in physical coordinate order."""
    tape, lengths = [], []
    for row, inspected in zip(rows, starts):
        n = len(row)
        wanted = set()
        for v in inspected:
            end = violation(row[v:]+row[:v])
            assert end is not None
            wanted.update((v+j) % n for j in range(end))
        a = sorted(inspected)
        for v, nxt in zip(a, a[1:]+[a[0]+n]):
            before = len(tape)
            absent = False
            for i in range(v, nxt):
                if i % n in wanted:
                    assert not absent
                    tape.append(row[i % n])
                else:
                    absent = True
            lengths.append(len(tape)-before)
    return Unary([len(a) for a in starts], w), Unary(lengths, w), Tape(tape, w)


def lookup(claim, public, l, rank):
    ranks, lengths, tape = claim
    a, b = ranks.partial(l), ranks.partial(l+1)
    assert 1 <= rank <= b-a
    inspected = public[l][:b-a]
    which = sorted(inspected).index(inspected[rank-1])
    lo, hi = lengths.partial(a), lengths.partial(b)
    off = lengths.partial(a+which)
    def read(n):
        return tape.cyclic((lo, hi), off, n)
    assert read(hi-lo)[1] > 0
    x, y = 0, hi-lo
    while y-x > 1:
        mid = (x+y)//2
        if read(mid)[1] > 0:
            y = mid
        else:
            x = mid
    return y, (lambda a, b: read(b)[0]-read(a)[0]), off+y > hi


def bisect_sums(own, low, raw, length):
    """0 removes the owner. 1 removes the rival."""
    l, r = 0, length
    x, y = own(l, r), low(l, r)
    if x > 0:
        return 0
    if y <= 0:
        return 1
    while r-l > 1:
        m = (l+r)//2
        a, b = own(l, m), own(m, r)
        c, d = low(l, m), low(m, r)
        if a+b != x:
            return 0
        if c+d != y:
            return 1
        if a < c:
            r, x, y = m, a, c
        else:
            l, x, y = m, b, d
        assert x < y
    return int(x == weight(raw[l]))


def claims(c):
    rng = Random(46913)
    for m in (9, 64, 127, 257):
        w = m.bit_length()
        for z in range(54):
            rows, starts, public = [], [], []
            for _ in range(4):
                # More than 1/64 zeros on the whole turn makes every start low.
                zeros = set(rng.sample(range(m), 1 + m//64 + rng.randrange(1+m//22)))
                rows.append([int(x not in zeros) for x in range(m)])
                order = rng.sample(range(m), m)
                public.append(order)
                starts.append(order[:rng.randint(1, 10 if m >= 10 else m)])
            claim = cyclic_claim(rows, starts, w)
            for l, a in enumerate(starts):
                for rank, v in enumerate(a, 1):
                    n, low, wrap = lookup(claim, public, l, rank)
                    raw = rows[l][v:]+rows[l][:v]
                    assert violation(raw) == n
                    assert low(0, n) == summary(raw[:n])[0]
                    high = [1]*m
                    if m >= 64:
                        high[63] = 0
                    assert violation(high) is None
                    own_tape = Tape(high, w)
                    def own(i, j):
                        return own_tape.range_sum(i, j)[0]
                    assert bisect_sums(own, low, raw, n) == 0
                    assert bisect_sums(own, low, high, n) == 1
                    def corrupt(i, j):
                        return 3*low(i, j) + (i != 0)
                    assert bisect_sums(own, corrupt, high, n) == 1
                    c["starts"] += 1
                    c["wrapped"] += wrap
                    c["full_turn"] += n == m
                    c["longer_than_64"] += n > 64
    assert min(c["wrapped"], c["full_turn"], c["longer_than_64"]) > 0


def compare_salts(x, y, raw, a, b):
    # Four 2-bit blocks. Radius one. Cumulative counts can be dishonest.
    left, right = 0, 4
    def dist(v, w):
        mask = (1 << (2*right)) - (1 << (2*left))
        return ((v ^ w) & mask).bit_count()
    while right-left > 1:
        mid = (left+right)//2
        if not a[left] <= a[mid] <= a[right]:
            return 0
        if not b[left] <= b[mid] <= b[right]:
            return 1
        mask = (1 << (2*mid)) - (1 << (2*left))
        if ((x ^ y) & mask).bit_count() > a[mid]-a[left] + b[mid]-b[left]:
            right = mid
        else:
            left = mid
    assert dist(x, y) > a[right]-a[left] + b[right]-b[left]
    if dist(x, raw) != a[right]-a[left]:
        return 0
    assert dist(y, raw) != b[right]-b[left]
    return 1


def salts(c):
    reports = [(0, *t) for t in product(range(2), repeat=4)]
    for x, y in [(0, 7), (153, 102), (36, 216)]:
        assert (x ^ y).bit_count() > 2
        for raw in range(256):
            def true_counts(v):
                return tuple(((v ^ raw) & ((1 << (2*i))-1)).bit_count() for i in range(5))
            first, second = true_counts(x), true_counts(y)
            for a, b in product(reports, repeat=2):
                removed = compare_salts(x, y, raw, a, b)
                assert (a != first or removed == 1) and (b != second or removed == 0)
                c["salt_comparisons"] += 1
                c["honest_salt"] += a == first or b == second

    # All nonempty choices of heavy halves in a two-level layout.
    halves = [(a, t) for t in (2, 8) for a in range(0, 16, t)]
    for n in range(1, len(halves)+1):
        for chosen in combinations(halves, n):
            used, served = set(), set()
            for a, t in chosen:
                used.update(range(a, a+t))
                served.update(range(a ^ t, (a ^ t)+t))
            assert len(served) <= 2*len(used)
            c["nonempty_routing_masks"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    counts = Counter()
    claims(counts)
    salts(counts)
    print(json.dumps(counts, sort_keys=True, indent=2))
