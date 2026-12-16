"""Cyclic window and owner tests on actual binary coordinates.

The ranking routine is the weighted construction of the preceding paper.
All words are numbered from bit zero. Standalone acceptance measures only
distinct rival positions, even if a caller has cached their values.
"""
from functools import cache
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "log-depth" / "code"))
from batch import bits, field, rankings, read, require


@cache
def windows(a, row, ratio=64):
    """Find all high starts and the exact sets read until first violation."""
    high = 0
    masks = []
    for start in range(a):
        zeros = used = 0
        for length in range(1, a+1):
            bit = 1 << ((start+length-1) % a)
            used |= bit
            zeros += int(not (row & bit))
            if ratio*zeros > length:
                break
        else:
            high |= 1 << start
        masks.append(used)
    return high, tuple(masks)


@cache
def prefixes(a, source, high, strict=False):
    """The returned masks belong to the rival buckets."""
    if high.bit_count() < a//2:
        raise ValueError("ineligible source")
    orders, _ = rankings(a)
    out = {}
    for j in range(a):
        if j != source:
            r = next(k for k, v in enumerate(orders[source, j]) if high >> v & 1)
            out[j] = sum(1 << k for k in orders[j, source][:r+1-int(strict)])
    require(sum(m.bit_count() for m in out.values()) <= 5*a, "prefix width")
    return out


def scan(a, starts, ask, cap, ratio=64):
    """Evaluate the complete rival list. The callback takes (bucket, bit)."""
    reads = rivals = 0
    for j, mask in starts.items():
        seen = ones = 0
        hit = False
        for start in bits(mask):
            zeros = 0
            for length in range(1, a+1):
                i = (start+length-1) % a
                b = 1 << i
                if not (seen & b):
                    if reads == cap:
                        return None, reads
                    seen |= b
                    ones |= ask(j, i) << i
                    reads += 1
                zeros += int(not (ones & b))
                if ratio*zeros > length:
                    break
            else:
                hit = True
        rivals += int(hit)
    return rivals, reads


def full(a, source, row, ask, t, cap, ratio=64):
    """Standalone check of a given source after reading its word."""
    h, _ = windows(a, row, ratio)
    if h.bit_count() < a//2:
        return False
    rival, _ = scan(a, prefixes(a, source, h), ask, cap, ratio)
    return rival is not None and rival <= t


def evaluate(a, rows, t, cap, ratio=64, strict=False):
    """Independent of the query order. Compare whole-window unions."""
    stats = [windows(a, y, ratio) for y in rows]
    passes = []
    for i, (h, _) in enumerate(stats):
        if h.bit_count() < a//2:
            continue
        used = rivals = 0
        for j, starts in prefixes(a, i, h, strict).items():
            high, checks = stats[j]
            rivals += int(bool(starts & high))
            union = 0
            for k in bits(starts):
                union |= checks[k]
            used += union.bit_count()
        if rivals <= t and used <= cap:
            passes.append(i)
    return passes


def prune(a, active, t):
    """Use only eligible sources' high sets. Keys are distinct buckets."""
    retained = []
    for i, high in active.items():
        pref = prefixes(a, i, high)
        count = sum(bool(pref[j] & other) for j, other in active.items() if i != j)
        if count <= t:
            retained.append(i)
    require(len(retained) <= 2*t+1, "pair count")
    return retained


def encode(a, slot):
    if a < 128 or a & (a-1) or not 0 <= slot < a*a//1024:
        raise ValueError("code parameters")
    m = a//16

    def linear(v):
        return sum(((i & v).bit_count() % 2) << i for i in range(m))

    return linear(slot % m) | (linear(slot//m) << m)


class Batch:
    """Use literal names with no errors for small-scale simulations only."""
    def __init__(self, a, assigned, start, t, cap, ratio=64):
        self.a, self.start = a, start
        self.slots = tuple(assigned)
        self.t, self.cap, self.ratio = t, cap, ratio
        self.index = {r: j for j, r in enumerate(self.slots)}
        if len(self.index) != len(self.slots) or not self.slots or a < 2 or a & (a-1):
            raise ValueError("invalid batch")
        self.log = a.bit_length()-1
        self.codes = tuple(encode(a, j) if a >= 128 else j for j in range(len(self.slots)))
        self.name = a//8 if a >= 128 else max(1, (len(self.slots)-1).bit_length())
        self.radius = a//128 if a >= 128 else 0
        self.first = start+a*(a+self.name)
        self.end = self.first+self.log*len(self.slots)

    def data(self, i):
        return self.start+i*(self.a+self.name)

    def private(self, r):
        return self.first+self.log*self.index[r]

    def word(self, r, i):
        # Sufficient positive source when all its rivals have zero data.
        return ((i << self.private(r)) | field(self.data(i), self.a)
                | (self.codes[self.index[r]] << (self.data(i)+self.a)))

    def propose(self, r, ask):
        i = read(ask, self.private(r), self.log)
        name = read(ask, self.data(i)+self.a, self.name)
        if (name ^ self.codes[self.index[r]]).bit_count() > self.radius:
            return None
        row = read(ask, self.data(i), self.a)
        if windows(self.a, row, self.ratio)[0].bit_count() < self.a//2:
            return None
        return i, row

    def screen(self, candidates, ask):
        active = {}
        owners = {}
        for r in candidates:
            p = self.propose(r, ask)
            if p is None:
                continue
            i, row = p
            require(i not in active, "two names")
            active[i] = windows(self.a, row, self.ratio)[0]
            owners[i] = r
        return [owners[i] for i in prune(self.a, active, self.t)]

    def passes(self, r, ask):
        p = self.propose(r, ask)
        if p is None:
            return False
        i, row = p
        return full(self.a, i, row, lambda j, k: ask(self.data(j)+k),
                    self.t, self.cap, self.ratio)

    def public(self, x):
        rows = [(x >> self.data(j)) & field(0, self.a) for j in range(self.a)]
        good = evaluate(self.a, rows, self.t, self.cap, self.ratio)
        out = set()
        for r in self.slots:
            j = (x >> self.private(r)) & (self.a-1)
            name = (x >> (self.data(j)+self.a)) & field(0, self.name)
            if j in good and (name ^ self.codes[self.index[r]]).bit_count() <= self.radius:
                out.add(r)
        return out

    @property
    def cost(self):
        return self.log+self.name+self.a+self.cap
