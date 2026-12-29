"""Check the near-capacity theorem using explicit layers and wall reachability."""
from collections import Counter
from itertools import combinations, product
from math import prod
from random import Random

RNG = Random(562331)


def solve(a, b, length, residue, rows):
    """Return an indexed long shift or None if impossible.

    Rows are short starts, strictly sorted. Every layer is represented here.
    The paper uses signed counting to handle the numerous regular tracks.
    """
    jmax = len(rows)
    cap = length // b
    assert jmax == (length - 1 - residue) // b + 1
    assert all(y >= x + a for row in rows for x, y in zip(row, row[1:]))
    high = b - residue
    if jmax == cap:
        return {(j, s): high for j, row in enumerate(rows) for s in row}
    end = length - residue - (jmax - 1) * b
    assert jmax == cap + 1 and 1 <= end < high
    occupied = {}
    for j, row in enumerate(rows):
        for s in row:
            occupied.setdefault(s // a, {})[j] = s
    prefix, suffix, middle = set(), set(), []
    for track in occupied.values():
        first = [j for j in range(jmax)
                 if j not in track and (j == 0 or j-1 in track)]
        last = [j for j in range(jmax)
                if j not in track and (j == jmax-1 or j+1 in track)]
        assert len(first) == len(last)
        if not first:
            return None
        prefix.update((j, s) for j, s in track.items() if j < first[0])
        suffix.update((j, s) for j, s in track.items() if j > last[-1])
        for lo, hi in zip(last, first[1:]):
            assert lo + 1 < hi
            middle.append([(j, track[j]) for j in range(lo + 1, hi)])
    def before(visited, v):
        j, s = v
        if j == 0:
            return False
        return any((j - 1, x) in visited and abs(x - s) < a for x in rows[j - 1])
    seen = set(prefix)
    for _ in range(len(middle)):
        out = set(seen)
        for run in middle:
            for i, v in enumerate(run):
                if before(seen, v):
                    out.update(run[i:])
                    break
        if out == seen:
            break
        seen = out
    if any(before(seen, v) for v in suffix):
        return None
    return {(j, s): high if (j, s) in seen else end
            for j, row in enumerate(rows) for s in row}


def test(a, b, length, residue, rows):
    """Reference calculation on every layer, including the wall checks."""
    current = {}
    for j, row in enumerate(rows):
        low = max(1, b - (residue + j * b))
        high = min(b, length - (residue + j * b))
        current = {s: max([low] + [v for x, v in current.items() if abs(s - x) < a])
                   for s in row}
        if any(v > high for v in current.values()):
            feasible = False
            break
    else:
        feasible = True
    ans = solve(a, b, length, residue, rows)
    assert (ans is not None) == feasible
    if ans is not None:
        for (j, s), z in ans.items():
            q = residue + j * b
            assert 1 <= z <= b and b <= q + z <= length
            assert j == 0 or all(ans[j-1, x] <= z or abs(s - x) >= a
                                 for x in rows[j-1])
    return feasible


def small():
    cases = yes = 0
    for width in range(2, 7):
        options = [tuple(x for x in range(width-1) if mask >> x & 1)
                   for mask in range(1 << (width-1)) if not mask & (mask << 1)]
        for j in range(2, 5):
            for rows in product(options, repeat=j):
                cases += 1
                yes += test(2, 3, 3*j - 1, 0, rows)
    print("near-capacity: exhaustive inputs, feasible", cases, yes)


def random():
    cases = yes = 0
    for _ in range(1600):
        a = RNG.randint(1, 7)
        b = RNG.randint(a, a + 8)
        length = RNG.randint(1, 15) * b + RNG.randrange(b)
        q = RNG.randrange(b)
        jmax = (length - 1 - q) // b + 1
        columns = RNG.randint(1, 13)
        holes = [set(RNG.sample(range(jmax), RNG.randint(1, min(4, jmax))))
                 for k in range(columns)]
        rows = []
        for j in range(jmax):
            row = []
            for k in range(columns):
                x = k*a + RNG.randrange(a)
                if j not in holes[k] and (not row or x >= row[-1] + a):
                    row.append(x)
            rows.append(row)
        cases += 1
        yes += test(a, b, length, q, rows)
    print("near-capacity: random inputs, feasible", cases, yes)


def examples():
    for n in range(2, 26):
        for shift in (0, 1):
            rows = [list(range(2, 2*n, 2)) if j else [] for j in range(n)]
            for j in range(n-1):
                rows[j].insert(0, shift if j == 0 else 0)
            assert test(2, 3, 3*n - 1, 0, rows) == (shift == 0)
    print("two full-track examples, sizes 2 through 25")


def aligned():
    """Horizontal progressions of tracks at prescribed sample indices."""
    cases = feasible = 0
    for n in range(1, 6):
        primes = (2, 3, 5, 7, 11)[:n]
        size = prod(primes)
        for _ in range(20):
            formula = [tuple(RNG.choice((-1, 1)) * RNG.randint(1, n)
                             for _ in range(RNG.randint(1, 3)))
                       for _ in range(RNG.randint(1, 9))]
            sat = any(all(any(bits[abs(lit)-1] == int(lit > 0) for lit in clause)
                          for clause in formula)
                      for bits in product((0, 1), repeat=n))
            rows = [list(range(0, 2*size, 2))]
            for clause in formula:
                m = prod({primes[abs(lit)-1] for lit in clause})
                starts = []
                for v in range(m):
                    if any(v % primes[abs(lit)-1] % 2 == int(lit > 0)
                           for lit in clause):
                        starts.extend(range(2*v, 2*size, 2*m))
                rows.append(sorted(starts))
            # As all starts are even, the same track is the only
            # possible predecessor in the preceding layer.
            common = set(rows[0])
            for row in rows[1:]:
                common.intersection_update(row)
            assert bool(common) == sat
            placements = solve(2, 3, 3*len(rows)-1, 0, rows)
            assert (placements is not None) == (not sat)
            cases += 1
            feasible += not sat
    print("aligned starts: formulas, feasible", cases, feasible)


def patterns():
    """Reconstruct exact rank and adjacency patterns by subtracting subpairs."""
    def pattern(u, v):
        return len(u), len(v), tuple(tuple(abs(x-y) < 2 for y in v) for x in u)

    def decorated(row):
        r = [(x, 1) for x in row]
        x, c = RNG.randint(0, 7), RNG.choice((1, 2, 3))
        r += [(x, c), (x, -c)]
        r.sort()
        for k in range(4):
            for seq in combinations(r, k):
                starts = tuple(x for x, _ in seq)
                if len(set(starts)) == k:
                    yield starts, prod(c for _, c in seq)

    options = [tuple(x for x in range(8) if m & (1 << x))
               for m in range(256) if not m & (m << 1) and m.bit_count() <= 3]
    count = 0
    for _ in range(50):
        rows = [RNG.choice(options) for _ in range(14)]
        exact = Counter(pattern(u, v) for u, v in zip(rows, rows[1:]))
        weights = [list(decorated(row)) for row in rows]
        raw = Counter()
        for U, V in zip(weights, weights[1:]):
            for x, cx in U:
                for y, cy in V:
                    raw[pattern(x, y)] += cx * cy
            count += 1
        for size in reversed(range(7)):
            for (u, v, matrix), weight in list(raw.items()):
                if u + v != size or weight == 0:
                    continue
                assert weight > 0
                for a in range(u+1):
                    for b in range(v+1):
                        if (u, v) == (a, b):
                            continue
                        for I in combinations(range(u), a):
                            for J in combinations(range(v), b):
                                sub = tuple(tuple(matrix[i][j] for j in J) for i in I)
                                raw[a, b, sub] -= weight
        assert raw == exact
    print("signed pair patterns: adjacent-layer pairs", count)


if __name__ == "__main__":
    small()
    random()
    examples()
    aligned()
    patterns()
    print("All checks passed.")
