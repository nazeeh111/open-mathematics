"""A Boolean description of the joint image of two strip orders.

The n*n variables are A_i < C_j in row-major order. The integer n*n+1
denotes the constant true, its negative the constant false. No SAT solver
is used in the differential check. It compares the entire set of extensions,
including different shuffles of the same pair of strips.
"""

from collections import defaultdict
from itertools import product
from pathlib import Path
import sys

from verify import raw_edges


def joint(word, upper, lower):
    """Yield clauses for the two orders with original cell IDs and orientations."""
    edges = list(raw_edges(word))
    n = (len(word) + 3) // 5
    yes = n*n + 1
    if sorted(upper) != list(range(2*n)) or sorted(lower) != list(range(n, 3*n)):
        raise ValueError('incorrect strip cells')
    if [v for v in upper if v >= n] != [v for v in lower if v < 2*n]:
        yield ()  # the common row must have a single order
        return

    u = {v: k for k, v in enumerate(upper)}
    v = {x: k for k, x in enumerate(lower)}

    def below(a, b):
        if a < n and b >= 2*n:
            return 1 + a*n + (b - 2*n)
        if a >= 2*n and b < n:
            return -(1 + b*n + (a - 2*n))
        pos = u if max(a, b) < 2*n else v
        return yes if pos[a] < pos[b] else -yes

    cells = range(3*n)
    table = [[below(a, b) for b in cells] for a in cells]
    for a, b in product(cells, repeat=2):
        yield (-table[a][b],) if a == b else (table[a][b], table[b][a])
    for a, b, c in product(cells, repeat=3):
        yield -table[a][b], -table[b][c], table[a][c]
    for a, b, _ in edges:
        yield (table[a][b],)
    for (a, b, p), (c, d, q) in product(edges, repeat=2):
        if p == q:
            yield -table[a][c], -table[c][b], -table[b][d]
        else:
            yield table[a][b], -table[a][b]


def truth_table(k):
    """A column per literal. Bit j records its value on assignment j."""
    all_bits = (1 << (1 << k)) - 1
    cols = {k+1: all_bits, -k-1: 0}
    for i in range(k):
        step = 1 << i
        cols[i+1] = (all_bits // ((1 << step) + 1)) << step
        cols[-i-1] = cols[i+1] ^ all_bits
    return cols


def census(n):
    if n not in range(1, 5):
        raise ValueError('the exhaustive test is for widths one through four')
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
    from strip_join import hinges, orders

    projected = defaultdict(int)
    total = 0
    for full in orders(3, n):
        rank = {x: j for j, x in enumerate(full)}
        z = sum(1 << (a*n+c) for a, c in product(range(n), repeat=2)
                if rank[a] < rank[2*n+c])
        key = (tuple(x for x in full if x < 2*n), tuple(x for x in full if x >= n))
        assert not projected[key] >> z & 1
        projected[key] |= 1 << z
        total += 1

    by_middle = defaultdict(list)
    strips = list(orders(2, n))
    for order in strips:
        lower = tuple(x+n for x in order)
        by_middle[tuple(x for x in lower if x < 2*n)].append(lower)
    results = [0, 0]
    truth = truth_table(n*n)
    true = n*n+1
    for upper in strips:
        for lower in by_middle[tuple(x for x in upper if x >= n)]:
            ranks = [{x: j for j, x in enumerate(order)} for order in (upper, lower)]
            label = []
            for a, b, _ in hinges(3, n):
                rank = ranks[int(b >= 2*n)]
                row, col = divmod(a, n)
                label.append(str((row+col+int(rank[a] > rank[b])) % 2))
            assignments = truth[true]
            for count, clause in enumerate(joint(''.join(label), upper, lower), start=1):
                if true in clause:
                    continue
                valid = 0
                for atom in clause:
                    valid |= truth[atom]
                assignments &= valid
            assert count == (3*n)**2 + (3*n)**3 + 5*n-3 + (5*n-3)**2
            assert assignments == projected.get((upper, lower), 0)
            results[not assignments] += 1
    print(n, 'columns,', *results, 'merging and failing pairs,', total,
          'full orders', flush=True)
    return tuple(results)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('verification needs assertions enabled')
    assert [census(n) for n in range(1, 5)] == [(4, 0), (32, 0), (600, 0), (6432, 32)]
