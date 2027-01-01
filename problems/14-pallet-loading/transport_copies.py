"""Interval orbits and finite copy schemes.

The interval counter uses the operations of Agol, Hass and Thurston
with fixed interior coordinates as in the 2026 Math Referee repair.
Only translations occur here. See the companion paper for the proof.
A pair (a, b, k) identifies the k
positions starting at a with the k positions starting at b, in order.
All coordinates in this file are zero based. Intervals are half open.
"""

from bisect import bisect_right
from math import gcd


def check(test, message="invalid interval data"):
    if not test:
        raise ValueError(message)


def _normalize(a, b, k):
    return (a, b, k) if a <= b else (b, a, k)


def _merge(pairs):
    """Replace two sufficiently overlapping periods by their gcd."""
    for i, (a, b, k) in enumerate(pairs):
        first = b - a
        if first > k:
            continue
        for j in range(i):
            x, y, m = pairs[j]
            second = y - x
            if second > m:
                continue
            if min(y + m, b + k) - max(x, a) >= first + second:
                low, high = min(x, a), max(b + k, y + m)
                p = gcd(first, second)
                pairs.pop(i)
                pairs[j] = low, low + p, high - low - p
                return True
    return False


def _slide(a, b, k, start, offset):
    """Transmit each covered interval as far left as the maximum permits."""
    if b < start:
        return a, b, k
    b -= offset * (1 + (b - start) // offset)
    if a >= start:
        a -= offset * (1 + (a - start) // offset)
    return _normalize(a, b, k)


def orbits(size, pairings, stats=None):
    """Count connected components without listing the positions."""
    check(type(size) is int and size >= 0)
    pairs = []
    for a, b, k in pairings:
        check(all(type(v) is int and v >= 0 for v in (a, b, k)))
        check(max(a, b) + k <= size)
        if k and a != b:
            pairs.append(_normalize(a, b, k))
    total = 0
    while pairs:
        # Count only an isolated suffix. Keep all interior gaps in place.
        active = max(y + j for _, y, j in pairs)
        total += size - active
        size = active
        while _merge(pairs):
            if stats is not None:
                stats["period merges"] += 1
        i = max(
            range(len(pairs)),
            key=lambda i: (pairs[i][1] + pairs[i][2], -pairs[i][1], -pairs[i][0]),
        )
        a, b, k = pairs.pop(i)
        check(a < b and b + k == size)
        pairs = [_slide(x, y, j, b, b - a) for x, y, j in pairs]
        if any(x == y for x, y, _ in pairs):
            pairs = [(a, b, k)] + [p for p in pairs if p[0] != p[1]]
            if stats is not None:
                stats["identity restarts"] += 1
            continue
        end = max([b] + [y + j for _, y, j in pairs])
        check(end < size)
        if end > b:
            pairs.append((a, b, end - b))
        size = end
        if stats is not None:
            stats["rounds"] += 1
    return total + size


class _Starts:
    """Functional graph on starts of substrings of one fixed length."""

    def __init__(self, scheme, length):
        self.size = scheme.size - length + 1
        self.pairs = []
        self.sinks = []
        end = 0
        for x, y, k in scheme.pairs:
            if k < length:
                continue
            if end < x:
                self.sinks.append((end, x))
            run = k - length + 1
            self.pairs.append((x, y, run))
            end = x + run
        if end < self.size:
            self.sinks.append((end, self.size))
        self.total = sum(r - l for l, r in self.sinks)
        self.stats = scheme.stats

    def valid(self):
        # Each component has exactly one sink or a cycle and no sink.
        return orbits(self.size, self.pairs, self.stats) == self.total

    def _in_prefix(self, source, stop):
        """Does the source reach a sink strictly before stop?"""
        extra = []
        first = None
        count = 0
        for l, r in self.sinks:
            if l >= stop:
                break
            n = min(stop, r) - l
            count += n
            if first is None:
                first = l
            else:
                extra.append((first, l, 1))
            if n > 1:
                extra.append((l, l + 1, n - 1))
        if not count:
            return False
        extra.append((source, first, 1))
        remain = orbits(self.size, self.pairs + extra, self.stats)
        check(remain in (self.total - count, self.total - count + 1))
        return remain == self.total - count + 1

    def locate(self, source):
        lo, hi = 0, self.size
        while lo + 1 < hi:
            middle = (lo + hi) // 2
            if self._in_prefix(source, middle):
                hi = middle
            else:
                lo = middle
        return lo


class Copies:
    """A sequence of literals (k=1) and contiguous exact copies.

    Entry (k,y,None) copies k positions from offset y in the final string.
    Entry (1,None,a) writes a literal. Cyclic copying is rejected.
    """

    def __init__(self, entries, stats=None):
        self.size = 0
        self.starts = []
        self.pairs = []
        self.literals = {}
        self.stats = stats
        self.lookup = {}
        for k, y, a in entries:
            x = self.size
            check(type(k) is int and k > 0)
            self.starts.append(x)
            self.size += k
            if y is None:
                check(k == 1 and a is not None)
                self.literals[x] = a
            else:
                check(type(y) is int and y >= 0 and a is None)
                self.pairs.append((x, y, k))
                self.lookup[x] = y - x
        check(all(y + k <= self.size for _, y, k in self.pairs))
        self.starts.append(self.size)
        if self.size:
            check(_Starts(self, 1).valid(), "cyclic copy")

    def locate(self, x, length=1, *, direct=True):
        """Find an equal occurrence at a terminal or phrase boundary."""
        check(0 <= x < self.size and 1 <= length <= self.size - x)
        # A bounded shortcut handles short paths and consecutive visits
        # to one translation. The orbit test handles everything else.
        if direct:
            for _ in range(len(self.starts)):
                i = bisect_right(self.starts, x) - 1
                l, r = self.starts[i : i + 2]
                if l in self.literals or x + length > r:
                    return x
                delta = self.lookup[l]
                if delta > 0:
                    steps = 1 + (r - length - x) // delta
                else:
                    steps = 1 + (x - l) // (-delta)
                x += steps * delta
        if self.stats is not None:
            self.stats["orbit searches"] += 1
        return _Starts(self, length).locate(x)

    def letter(self, x):
        return self.literals[self.locate(x)]

    def grammar(self, rope):
        """Compile the whole array to a shared binary concatenation tree."""
        if not self.size:
            return 0
        root = ((self.size - 1).bit_length(), 0)
        computed = {}
        todo = [(root, None)]
        while todo:
            key, pieces = todo.pop()
            if key in computed:
                continue
            level, x = key
            if level == 0:
                word = rope.literal(self.letter(x))
            elif pieces is None:
                n = min(1 << level, self.size - x)
                a = self.locate(x, n)
                stop = a + n
                half = 1 << (level - 1)
                pieces = []
                while a < stop:
                    l = a - a % half
                    r = min(stop, l + half)
                    pieces.append(((level - 1, l), a - l, r - l))
                    a = r
                check(1 <= len(pieces) <= 3)
                todo.append((key, pieces))
                for child, _, _ in pieces:
                    if child not in computed:
                        todo.append((child, None))
                continue
            else:
                word = rope.combine(rope.slice(computed[c], u, v) for c, u, v in pieces)
            computed[key] = word
        if self.stats is not None:
            self.stats["dyadic blocks"] += len(computed)
        return computed[root]
