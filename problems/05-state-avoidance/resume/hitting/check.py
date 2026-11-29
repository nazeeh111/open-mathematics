"""Test the affine hitting-set bound using exact integer arithmetic."""
from itertools import combinations
from math import gcd
from functools import reduce
from pathlib import Path


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


class Basis:
    def __init__(self):
        self.rows = {}

    def add(self, vector):
        v = list(vector)
        for i in range(len(v)):
            x = v[i]
            if not x:
                continue
            if i not in self.rows:
                self.rows[i] = v
                return
            row = self.rows[i]
            v = [row[i] * a - x * b for a, b in zip(v, row)]
            divisor = reduce(gcd, v, 0)
            if divisor:
                v = [a // divisor for a in v]


def image(mask, letter):
    out = 0
    for i in bits(mask):
        out |= 1 << letter[i]
    return out


def escape_steps(n, r, fibers):
    # A transversal of fewer than r states can be padded to mass r-1.
    # Adding one token in each possible position yields n independent rows.
    # Otherwise the only admissible rows are size-r transversal indicators.
    def hits(s):
        return all(s & f for f in fibers)

    if r >= 2 and any(hits(sum(1 << i for i in t))
                      for t in combinations(range(n), r - 1)):
        return None
    basis = Basis()
    for support in combinations(range(n), r):
        mask = sum(1 << i for i in support)
        if hits(mask):
            basis.add([int(bool(mask & (1 << i))) for i in range(n)])
    return len(basis.rows) if len(basis.rows) < n else None


def test(letters, q):
    n = len(letters[0])
    cap = 2 * n - 2
    # Pool all reachable supports of one common size through a given depth.
    # Record each increase in the dimension of their incidence-row span.
    start = (1 << n) - 1
    seen = set()
    frontier = {start}
    profiles = []
    rows = {}
    for depth in range(cap + 1):
        changed = set()
        for mask in sorted(frontier):
            r = mask.bit_count()
            basis = rows.setdefault(r, Basis())
            old = len(basis.rows)
            basis.add([int(bool(mask & (1 << i))) for i in range(n)])
            if len(basis.rows) > old:
                changed.add(r)
        profiles.extend((depth, r, len(rows[r].rows)) for r in sorted(changed))
        seen.update(frontier)
        frontier = {image(s, a) for s in frontier for a in letters} - seen
        if not frontier:
            break
    fibers = frontier = {1 << q}
    best = [None, None]
    cache = {}
    for k in range(cap + 1):
        if 0 in frontier:
            break  # An avoiding word was already found by the reverse BFS.
        minimal = tuple(sorted(f for f in fibers if not any(g != f and g & f == g for g in fibers)))
        for p, r, h in profiles:
            if p + k > cap:
                continue
            key = (r, minimal)
            if key not in cache:
                cache[key] = escape_steps(n, r, minimal)
            b = cache[key]
            if b is None:
                continue
            for mode, count in enumerate((1, h)):
                steps = max(0, b - count + 1)
                if p + steps + k <= cap:
                    result = (p + steps + k, k, p, r, b, count)
                    if best[mode] is None or result < best[mode]:
                        best[mode] = result
        nxt = {sum(1 << i for i, x in enumerate(a) if f & (1 << x))
               for a in letters for f in frontier} - fibers
        if not nxt:
            break
        frontier = nxt
        fibers = fibers | nxt
    return best


if __name__ == '__main__':
    directory = Path(__file__).resolve().parents[2] / 'search'
    for file, phase in [('results.txt', 'reference'), ('exception.txt','exception-reference')]:
        for line in (directory / file).read_text().splitlines():
            parts = line.split()
            if len(parts) < 6 or parts[0] != 'witness' or parts[2] != phase:
                continue
            n, q, known = map(int, (parts[1],parts[3],parts[4]))
            if n > 9:
                continue
            letters = [tuple(ord(x) - ord('a') for x in row) for row in parts[5:]]
            print(n, phase, q, known, test(letters, q), flush=True)
