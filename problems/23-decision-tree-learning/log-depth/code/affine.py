"""Affine cells by pivot coordinates. Rows are parity equations over F2."""
from collections import Counter
from itertools import combinations

from batch import bits, field, require


def parity(word):
    return word.bit_count() & 1


class Cell:
    """The equation for pivot i is x_i = parity(x & linear) XOR bit."""
    def __init__(self, equations=()):
        self.rows = {}
        self.pivots = 0
        for mask, bit in equations:
            self.reveal(mask, bit)

    def copy(self):
        child = Cell()
        child.rows = dict(self.rows)
        child.pivots = self.pivots
        return child

    def reveal(self, mask, bit):
        for i in bits(mask & self.pivots):
            linear, rhs = self.rows[i]
            mask ^= linear | (1 << i)
            bit ^= rhs
        if not mask:
            if bit:
                raise ValueError("inconsistent restriction")
            return
        low = mask & -mask
        pivot = low.bit_length()-1
        self.pivots |= low
        for i, (old, value) in self.rows.items():
            if old & low:
                self.rows[i] = old ^ mask, value ^ bit
        self.rows[pivot] = mask ^ low, bit

    def point(self, seed):
        value = seed & ~self.pivots
        for i, (mask, bit) in self.rows.items():
            value |= (parity(mask & seed) ^ bit) << i
        return value

    def holds(self, x):
        return all((x >> i & 1) == parity(x & mask) ^ bit
                   for i, (mask, bit) in self.rows.items())

    def frozen(self, i):
        return i in self.rows and self.rows[i][0] == 0


def refine(cell, signals, h, x):
    """Compute only the branch containing x, including newly pivotal signals."""
    require(cell.holds(x), "point outside the cell")
    out = cell.copy()
    processed = set()
    zeros = set()
    while True:
        mask = next((block for block in signals if block not in processed
                     and block & out.pivots == block), None)
        if mask is None:
            break
        processed.add(mask)
        start = (mask & -mask).bit_length()-1
        prefix = field(start, h)
        require(mask == field(start, 2*h), "wrong block")
        for i in range(start, start+h):
            out.reveal(1 << i, (x >> i) & 1)
            require(out.frozen(i), "unfixed prefix")
        if prefix & ~x:
            zeros.add(start)
    require(out.pivots & cell.pivots == cell.pivots and out.holds(x), "refinement")
    require(2*h*len(processed) <= len(out.rows) <= len(cell.rows)+h*len(processed),
            "disjoint block count")
    require(len(out.rows) <= 2*len(cell.rows), "rank growth")
    return out, zeros, len(processed)-len(zeros)


def cells(n):
    """Enumerate all affine cells via reduced echelon matrices."""
    for rank in range(n+1):
        for pivots in combinations(range(n), rank):
            free = [i for i in range(n) if i not in pivots]
            allowed = [(v, j) for v, i in enumerate(pivots) for j in free if j > i]
            for values in range(1 << len(allowed)):
                rows = [1 << p for p in pivots]
                for j in bits(values):
                    a, i = allowed[j]
                    rows[a] |= 1 << i
                for rhs in range(1 << rank):
                    yield Cell((mask, rhs >> j & 1) for j, mask in enumerate(rows))


def all_six():
    """Validate the affine refinement and its full partition on the cube."""
    signals = [3, 12, 48]
    total = branches = typical = points = promotions = 0
    counts = Counter()
    for cell in cells(6):
        total += 1
        counts[len(cell.rows)] += 1
        originals = {x for x in range(64) if cell.holds(x)}
        require(len(originals) == (1 << (6-len(cell.rows))), "cell size")
        remaining = set(originals)
        while remaining:
            x = min(remaining)
            part, zeros, bad = refine(cell, signals, 1, x)
            here = {y for y in range(64) if part.holds(y)}
            require(here <= remaining and x in here, "partition")
            remaining -= here
            branches += 1
            points += len(here)
            full = {i for i, mask in enumerate(signals)
                    if mask & part.pivots == mask}
            promotions += int(any(signals[i] & cell.pivots != signals[i] for i in full))
            for y in here:
                other, z, flagged = refine(cell, signals, 1, y)
                require(other.rows == part.rows and zeros == z and bad == flagged, "branch")
            if bad:
                require(all(y & 21 for y in here), "exceptional prefix")
            else:
                typical += 1
                for y in here:
                    require(all(y & signals[i] != signals[i] for i in full),
                            "unprotected pivotal signal")
                # Force every negative signal using free zeroes.
                zeroed = part.point(0)
                require(all(zeroed & mask != mask for mask in signals), "joint force")
    require(total == 26387 and promotions > 0, "cell enumeration")
    return dict(subspaces=total, points=points, by_rank=[counts[i] for i in range(7)],
                refined=branches, good=typical, new_full=promotions)


def chain():
    # The first block's 2h bits are pivotal. Its prefix is copied from
    # the second block. Each successive block gains its missing prefix
    # when we restrict the previous one. Without retaining pivots, or
    # without iterating, the last block would still have no protected zero.
    h, n = 8, 7
    blocks = [field(i*2*h, 2*h) for i in range(n)]
    start = 2*h*n
    # Construct the echelon equations directly. For each later
    # block only the prefix is initially pivotal. Its suffix becomes
    # pivotal when the previous prefix is revealed.
    cell = Cell()
    for j in range(n):
        for i in range(h):
            idx = j*2*h+i
            nxt = (j+1)*2*h+h+i if j+1 < n else start+i
            cell.rows[idx] = 1 << nxt, 0
            cell.pivots |= 1 << idx
    for i in range(h, 2*h):
        cell.rows[i] = 0, 1
        cell.pivots |= 1 << i
    part, zeros, bad = refine(cell, blocks, h, cell.point(0))
    require(len(cell.rows) == 64 and len(part.rows) == 120, "cascade size")
    require(len(zeros) == n and not bad, "cascade resolution")
    _, _, flags = refine(cell, blocks, h, cell.point((1 << (start+h))-1))
    require(flags == n, "exceptional chain")
    from fractions import Fraction as Q
    exceptional = 1-Q(255, 256)**n
    require(exceptional < Q(1, 16), "prefix mass")
    return dict(rank=len(cell.rows), final=len(part.rows), signals=n, h=h,
                exceptional=str(exceptional))


if __name__ == "__main__":
    print(chain())
    print(all_six())
