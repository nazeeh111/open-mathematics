"""Split a sorter into two half sorters and test an arbitrary pair of halves.

Run without arguments for the complete small censuses and the signed controls.
With two files, each of d matchings on m wires, report a necessary condition
for depth d+1 at width 2m. Number the upper half in reverse physical order.
"""
import argparse
from collections import Counter
from functools import lru_cache
from pathlib import Path
import subprocess

from check import parse_rows
from controls import run
from minfour import build_at
from projections import apply, free, masks, read, require, sorts

ROOT = Path(__file__).resolve().parent


def bits(x):
    while x:
        yield (x & -x).bit_length()-1
        x &= x-1


def fields(m, net):
    """Move the first minima to the left and the first maxima to the right."""
    n = 2*m
    require(len(net[0]) == m, "expected a full opening")
    pos = [None]*n
    for u, (i, j) in enumerate(net[0]):
        pos[i], pos[j] = u, n-1-u
    out = []
    for row in net:
        lower, upper, cross = [], [], []
        for i, j in row:
            if pos[i] > pos[j]:
                pos[i], pos[j] = pos[j], pos[i]
            a, b = pos[i], pos[j]
            if b < m:
                lower.append((a, b))
            elif a >= m:
                upper.append((n-1-b, n-1-a))
            else:
                cross.append((a, n-1-b))
        out.append((lower, upper, cross))
    require(pos == list(range(n)), "unexpected final permutation")
    return out


def signed(m, net):
    """Read an already oriented schedule, retaining its first pairing."""
    n = 2*m
    out = []
    for row in net:
        a = [(i, j) for i, j in row if j < m]
        b = [(n-1-j, n-1-i) for i, j in row if i >= m]
        c = [(i, n-1-j) for i, j in row if i < m <= j]
        out.append((a, b, c))
    require(len(out[0][2]) == m, "not a pairing across the halves")
    return out


def timetable(m, side, start):
    """Available crossing times on a trajectory with just one occupied wire."""
    x = 1 << start
    times = 0
    for t, row in enumerate(side):
        if all(not x & ((1 << a) | (1 << b)) for a, b in row):
            times |= 1 << t
        x = run(row, x)
    require(x == 1 << (m-1), "side lost the maximum")
    return times


def opportunities(m, side):
    """(hit, bad) on all m-bit words by direct suffix simulation."""
    current = list(masks(m))
    result = []
    final = apply(side, current)
    target = [0]+final[:-1]
    for t, row in enumerate(side):
        current = apply([row], current)
        slots = []
        for i in free(row, m):
            altered = current[:]
            altered[i] = 0
            produced = apply(side[t+1:], altered)
            error = 0
            for a, b in zip(produced, target, strict=True):
                error |= a ^ b
            slots.append((current[i], error & current[i]))
        result.append(slots)
    return result


def acceptance(m, side):
    opt = opportunities(m, side)
    incoming = masks(m)
    nonzero = (1 << (1 << m))-2

    @lru_cache(None)
    def accepts(available, unhit):
        if not unhit:
            return True
        if not available:
            return False
        t = (available & -available).bit_length()-1
        rest = available & (available-1)
        if accepts(rest, unhit):
            return True
        return any(not bad & unhit and hit & unhit and accepts(rest, unhit & ~hit)
                   for hit, bad in opt[t])

    return lambda times, i: accepts(times, nonzero & ~incoming[i])


def graph(m, lower, upper):
    require(len(lower) == len(upper), "depths must agree")
    require(sorts(m, lower) and sorts(m, upper), "both halves must sort")
    a, b = acceptance(m, lower), acceptance(m, upper)
    u = [timetable(m, lower, i) for i in range(m)]
    v = [timetable(m, upper, i) for i in range(m)]
    return [sum(1 << j for j in range(m) if a(v[j], i) and b(u[i], j))
            for i in range(m)]


def obstruction(edges):
    """Return a Hall witness, or None if there is a perfect matching."""
    for s in range(1, 1 << len(edges)):
        neighbors = 0
        for i in bits(s):
            neighbors |= edges[i]
        if neighbors.bit_count() < s.bit_count():
            return s, neighbors
    return None


def schedule(m, rows):
    first = rows[0][2]
    lower, upper, cross = zip(*rows[1:])
    edges = graph(m, lower, upper)
    require(all(edges[i] >> j & 1 for i, j in first) and not obstruction(edges),
            "known pairing rejected")
    return first, lower, upper, cross


def level_cost(m, side):
    """Minimum number of initial ones needed to occupy each slot without crossings."""
    states = list(range(1 << m))
    result = []
    for row in side:
        cost = [m+1]*m
        for x, y in enumerate(states):
            states[x] = run(row, y)
            for i in bits(states[x]):
                cost[i] = min(cost[i], x.bit_count())
        result.append(cost)
    return result


def terminal(x, y, lower, upper, cross):
    for a, b, c in zip(lower, upper, cross, strict=True):
        x = run(a, x)
        y = run(b, y)
        for i, j in c:
            if x >> i & 1 and y >> j & 1:
                x ^= 1 << i
                y ^= 1 << j
    return x, y


def packed(m, x, y):
    return x | sum(1 << (2*m-1-j) for j in range(m) if not (y >> j & 1))


def inspect(m, net, rows):
    first, lower, upper, cross = schedule(m, rows)
    a, b = level_cost(m, lower), level_cost(m, upper)
    count = Counter()
    failed = Counter()
    seen = set()
    for x in range(1 << m):
        avail = sum(1 << j for i, j in first if not x >> i & 1)
        y = avail
        while True:
            k = min(x.bit_count(), y.bit_count())
            count[k] += 1
            p, q = terminal(x, y, lower, upper, cross)
            z = packed(m, x, y)
            for row in net:
                z = run(row, z)
            require(z == packed(m, p, q), "disagreement with physical wires")
            if z != (1 << (2*m)) - (1 << (2*m-z.bit_count())):
                failed[k] += 1
            # Erase crosses whose two pure costs sum to this weight. If a
            # first such gate fires, the network's output must agree with
            # the output after removing one input token on each side.
            w = x.bit_count()+y.bit_count()
            u, v = x, y
            for t, c in enumerate(cross):
                u, v = run(lower[t], u), run(upper[t], v)
                hits = [(i, j) for i, j in c if u >> i & 1 and v >> j & 1]
                require(all(a[t][i]+b[t][j] <= w for i, j in hits), "premature hit")
                tight = [(i, j) for i, j in hits if a[t][i]+b[t][j] == w]
                if tight:
                    require(len(tight) == 1, "two tight hits")
                    u0, v0 = terminal(x & (x-1), y & (y-1), lower, upper, cross)
                    require((p, q) == (u0, v0), "two-token reduction")
                    seen.add((w, t))
                    break
                for i, j in hits:
                    u ^= 1 << i
                    v ^= 1 << j
            if not y:
                break
            y = (y-1) & avail
    require(sum(count.values()) == 3**m and seen, "incomplete signed traversal")
    return [count[k] for k in range(m//2+1)], [failed[k] for k in range(m//2+1)]


def audit():
    expected = [(3, 4, 60, 60, 17, 14), (3, 3, 6, 6, 2, 0),
                (4, 5, 8373, 2655, 213, 203), (4, 4, 348, 12, 3, 0),
                (5, 5, 4320, 2010, 53, 0), (6, 6, 8976780, 340155, 1119, 0)]
    binary = build_at(ROOT, "pulsecensus")
    try:
        totals = [tuple(map(int, line.split())) for line in
                  subprocess.check_output([str(binary)], text=True).splitlines()]
        require(totals == expected, "pulse counts")
        print("Half width, depth, sorters, retained, profiles, compatible", totals, flush=True)
    finally:
        binary.unlink(missing_ok=True)
    for m in range(2, 10):
        data = fields(m, read(2*m))
        ordinary = [list(a)+[(2*m-1-j, 2*m-1-i) for i, j in b] +
                    [(i, 2*m-1-j) for i, j in c] for a, b, c in data]
        require(sorts(2*m, ordinary), "transport lost a sorter")
        _, errors = inspect(m, ordinary, data)
        require(not any(errors), "failed positive control")
    for m, depth, expected_counts, expected_failures in [
            (7, 8, [255, 840, 882, 210], [0, 0, 672, 210]),
            (9, 10, [1023, 4518, 7884, 5376, 882], [0, 0, 436, 1074, 422])]:
        path = ROOT / f"networks/pulse{2*m}.txt"
        net = parse_rows(path.read_text().splitlines(), 2*m, depth)
        result = inspect(m, net, signed(m, net))
        require(result == (expected_counts, expected_failures), "pulse control mismatch")
        print(path.name, *result, flush=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("half_width", nargs="?", type=int)
    ap.add_argument("files", nargs="*", type=Path)
    args = ap.parse_args()
    m = args.half_width
    if m is None:
        audit()
        return
    require(2 <= m <= 9 and len(args.files) == 2, "expected width and two half sorters")
    sides = []
    for path in args.files:
        rows = path.read_text().splitlines()
        sides.append(parse_rows(rows, m, len(rows)))
    edges = graph(m, *sides)
    obstruction_pair = obstruction(edges)
    print("Allowed partners, one-based", [[i+1 for i in bits(e)] for e in edges])
    if obstruction_pair is None:
        print("Pulse test passes. The joint crossing choices still need checking.")
    else:
        print("Impossible pairing. Deficient set and neighbors",
              [[i+1 for i in bits(x)] for x in obstruction_pair])


if __name__ == "__main__":
    main()
