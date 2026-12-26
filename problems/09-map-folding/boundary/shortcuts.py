"""Reconstruct the paper's examples from cell ranks. Run with Python 3.10+.

Index columns from zero. Step i goes from column i to column i+1.
An interval [i,j] of steps has columns i through j+1. All computations
use the two rows directly. The chart is called only for a final comparison.
"""
from itertools import combinations

from flat import fold
from samples import EXAMPLES


def alternates(edge, other):
    lo, hi = sorted(edge)
    a, b = other
    return (lo < a < hi) != (lo < b < hi)


def physical(rows):
    top, bottom = rows
    n = len(top)
    assert n == len(bottom) and n > 0 and len(set(top + bottom)) == 2*n
    pages = [[], [], list(zip(top, bottom))]
    for row in rows:
        for i in range(n-1):
            pages[i % 2].append((row[i], row[i+1]))
    return not any(alternates(a, b) for page in pages for a, b in combinations(page, 2))


def word(rows):
    """Return the original bit string and the minority positions."""
    top, bottom = rows
    n = len(top)
    bits = []
    for r, row in enumerate(rows):
        for c in range(n):
            if c+1 < n:
                bits.append((row[c] > row[c+1]) ^ ((r+c) % 2))
            if r == 0:
                bits.append((row[c] > bottom[c]) ^ (c % 2))
    letters = []
    for c in range(n-1):
        vertex = bits[2*c], bits[min(2*c+3, 2*n-2)], bits[2*n-1+c], bits[2*c+1]
        assert sum(vertex) in (1, 3)
        letters.append("NESW"[vertex.index(int(sum(vertex) == 1))])
    return "".join(map(str, bits)), "".join(letters)


class Path:
    def __init__(self, rows, first):
        assert physical(rows) and first in (-1, 1)
        self.rows = rows
        self.n = len(rows[0])
        self.bits, self.compass = word(rows)
        self.intervals = [sorted(pair) for pair in zip(*rows)]
        self.direction = [first]
        self.height = [int(first < 0)]
        self.charge = {}
        top, bottom = rows
        for i in range(self.n-1):
            t = self.direction[-1]
            h = self.height[-1]
            if self.contains(i, i+1) or self.contains(i+1, i):
                self.direction.append(-t)
                self.height.append(h + (t if self.contains(i, i+1) else -t))
            else:
                self.direction.append(t)
                self.height.append(h)
                face = 1 if top[i] > bottom[i] else -1
                self.charge[i] = t * face * (1 if top[i] < top[i+1] else -1)
        self.desc = {i: {j for j in self.charge if (i-j) % 2 == 0 and
                         ((self.contains(i, j) and self.contains(i+1, j+1)) or
                          (self.contains(i, j+1) and self.contains(i+1, j)))}
                     for i in self.charge}

    def contains(self, i, j):
        a, b = self.intervals[i]
        c, d = self.intervals[j]
        return a < c < d < b

    def crossing(self, i, k):
        """Signed contribution across the cut just before step k."""
        if i < k:
            return -sum(self.charge[j] for j in self.desc[i] if j >= k)
        return sum(self.charge[j] for j in self.desc[i] if j < k)

    def check_active(self):
        for i, e in self.charge.items():
            t = self.direction[i]
            assert self.height[i] == int(t < 0) - 2*t*e*self.crossing(i, i)
            assert sum(self.charge[j] for j in self.desc[i]) == (-e if t > 0 else 0)

    def check_core(self):
        self.check_active()
        assert self.n > 2 and 0 in self.charge and self.n-2 in self.charge
        for k in self.charge:
            if k:
                assert any(self.crossing(i, k) for i in self.charge)

    def shortcuts(self):
        """Test the hypotheses of Sealed.use_clip, then verify its conclusions."""
        for i, j in combinations(self.charge, 2):
            if i == 0 or j == self.n-2 or (j-i) % 2:
                continue
            if any(not (i <= x <= j) for z in self.charge if i <= z <= j
                   for x in self.desc[z]):
                continue
            rows = [row[:i+1] + row[j+1:] for row in self.rows]
            if not physical(rows):
                continue
            outer = Path(rows, self.direction[0])
            if outer.height[i+1] != self.height[j+1]:
                continue
            if i in outer.charge and self.direction[i] > 0:
                continue
            block = Path([row[i:j+2] for row in self.rows], self.direction[i])
            block.check_active()
            outer.check_core()
            assert sum(block.charge.values()) == outer.charge.get(i, 0)
            assert sum(self.charge.values()) == sum(outer.charge.values())
            yield i, j, block, outer


def replay():
    for tag, first, rows in EXAMPLES:
        path = Path(rows, first)
        path.check_core()
        choices = list(path.shortcuts())
        assert choices
        i, j, block, outer = choices[0]
        if tag == "worked":
            assert path.bits == "0000010111101010111101110010"
            assert path.compass == "SENNENNWS" and (i, j) == (2, 6)
            assert list(path.charge.values()) == [1, 1, 1, -1, -1, -1]
            assert [path.height[x] for x in path.charge] == [1, 0, 0, 1, 1, 2]
            assert path.desc == {0: set(), 2: {6}, 3: {5}, 5: set(), 6: set(), 8: {0}}
            assert outer.compass == "SEEWS" and block.compass == "NNENN"
            assert all(fold(p.compass) for p in (path, block, outer))
        print(f"{tag} ({path.n} columns)  {len(choices)} shortcuts  "
              f"steps {i} to {j} give {outer.n} columns")
    assert fold("ENWS")
    assert not any(fold(w) for w in ("NEWN", "NEWS", "SEWN", "SEWS"))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    replay()
