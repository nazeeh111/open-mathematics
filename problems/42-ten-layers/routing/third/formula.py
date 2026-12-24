"""Two-SAT test for half the inputs to pass independently."""
from itertools import product
from random import Random
from pathlib import Path

import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[2]/"encounters"))
from centres import bits, require
from diagrams import matchings


def clause_graph(n, rows):
    require(n % 2 == 0 and sorted(i for pair in rows[0] for i in pair) == list(range(n)),
            "the first row must be perfect")
    mode, ports, edges = [0]*n, [0]*n, [0]*n
    for j, (a, b) in enumerate(rows[0]):
        # A low port holds zero or a free bit, a high port one or a free bit.
        mode[b] = 1
        ports[a], ports[b] = 1 << (2*j), 1 << (2*j+1)
    for layer in rows[1:]:
        for a, b in layer:
            for i, j in product(bits(ports[a]), bits(ports[b])):
                # Exclude selecting both origins.
                edges[i] |= 1 << (j ^ 1)
                edges[j] |= 1 << (i ^ 1)
            if mode[a] != mode[b]:
                if mode[a]:
                    ports[a], ports[b] = ports[b], ports[a]
                    mode[a], mode[b] = 0, 1
            elif mode[a]:
                ports[a] |= ports[b]
                ports[b] = 0
            else:
                ports[b] |= ports[a]
                ports[a] = 0
    return edges


def satisfiable(edges):
    reach = edges.copy()
    for i, extension in enumerate(reach):
        for j, row in enumerate(reach):
            if row >> i & 1:
                reach[j] |= extension
    return not any((reach[i] >> (i+1)) & (reach[i+1] >> i) & 1
                   for i in range(0, len(edges), 2))


def direct(n, rows, choice):
    v = [0]*n
    for j, (a, b) in enumerate(rows[0]):
        v[a], v[b] = (0, 1) if choice >> j & 1 else (1, 2)
    for row in rows[1:]:
        for a, b in row:
            if v[a] == v[b] == 1:
                return False
            if v[a] > v[b]:
                v[a], v[b] = v[b], v[a]
    return True


def compare(n, rows):
    edges = clause_graph(n, rows)
    count = 0
    for word in range(1 << (n//2)):
        want = direct(n, rows, word)
        truth = sum(1 << (2*i+((word >> i) & 1)) for i in range(n//2))
        ok = all(not (edges[i] & ~truth) for i in bits(truth))
        require(ok == want, "clause interpretation")
        count += want
    require(satisfiable(edges) == bool(count), "two-SAT")
    return count


def controls():
    schedules = assignments = 0
    for n in (4, 6):
        first = tuple((j, j+1) for j in range(0, n, 2))
        for a, b in product(matchings(tuple(range(n))), repeat=2):
            compare(n, [first, a, b])
            schedules += 1
            assignments += 1 << (n//2)
    print("Small two-SAT tests", schedules, assignments, flush=True)
    rng = Random(381)
    for n in range(8, 19, 2):
        for _ in range(24):
            rows = []
            for t in range(1+rng.randrange(8)):
                a = list(range(n))
                rng.shuffle(a)
                rows.append([tuple(sorted((x, y))) for x, y in zip(a[::2], a[1::2])
                             if not t or rng.randrange(4)])
            compare(n, rows)
    print("Two-SAT compared with direct routing through width eighteen", flush=True)


def read(n, text):
    rows = []
    for line in text.splitlines():
        row = []
        free = set(range(n))
        for edge in line.split():
            i, j = [int(x)-1 for x in edge.split(",")]
            require(i in free and j in free and i < j, "invalid edge")
            free -= {i, j}
            row.append((i, j))
        rows.append(row)
    return rows


if __name__ == "__main__":
    n = int(sys.argv[1])
    rows = read(n, Path(sys.argv[2]).read_text())
    print("A routing exists" if satisfiable(clause_graph(n, rows[:3])) else "No such routing")
