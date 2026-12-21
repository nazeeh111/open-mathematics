"""Check the restrictions on known optimal-depth sorters, including both 17s."""
from collections import Counter
from itertools import combinations
from pathlib import Path

from centres import bad, bits, compatible, encode, inputs, relabel, require, schedules, step
from support import routes


def read(path):
    return tuple(tuple(tuple(int(z)-1 for z in pair.split(",")) for pair in line.split())
                 for line in path.read_text().splitlines())


def colours(rows, n):
    links = [[] for _ in range(n)]
    for r in rows[:2]:
        for i, j in r:
            links[i].append(j)
            links[j].append(i)
    fixed = {v for pair in rows[0] for v in pair}
    raw, = set(range(n))-fixed
    seen = set()
    choices = [()]
    for i in (raw, *range(n)):
        if i in seen:
            continue
        colour = {i: 0}
        queue = [i]
        for v in queue:
            for u in links[v]:
                if u not in colour:
                    colour[u] = 1-colour[v]
                    queue.append(u)
                require(colour[u] != colour[v], "not bipartite")
        seen.update(queue)
        groups = [tuple(v for v in queue if colour[v] == j) for j in (0, 1)]
        if i == raw:
            choices = [groups[0]]
        else:
            choices = [a+b for a in choices for b in groups]
    return choices


def extension(rows, n, live):
    m = len(live)
    require(n == 2*m-1, "wrong colour class")
    low = [a for a, _ in rows[0] if a not in live]
    high = [b for _, b in rows[0] if b not in live]
    order = low+list(live)+high
    r = len(low)
    z = relabel(rows, [order.index(i) for i in range(n)])
    # Find the actual incidences, then enlarge singleton sets to two.
    out = list(range(r))+list(range(m+r, n))
    central = set(range(r, r+m))
    sides = []
    for t in (0, 1):
        pairs = {}
        for i, j in z[t]:
            if i in central:
                i, j = j, i
            require(i in out and j in central, "wrong crossing")
            pairs[i] = j-r
        sides.append(pairs)
    first, second = sides
    require(set(first) == set(out), "not maximal")
    second = {i: j for i, j in second.items() if first[i] != j}
    for i in out:
        if i not in second:
            second[i] = min(set(range(m)) - set(second.values()) - {first[i]})
    return z, central, {i: (1 << first[i]) | (1 << second[i]) for i in out}


def restriction(rows, n, live):
    m = len(live)
    z, C, incidences = extension(rows, n, live)
    r = min(C)
    P = tuple(tuple((i-r, j-r) for i, j in row if i in C and j in C)
              for row in z[2:])
    wires = inputs(m)
    active = []
    for row in P:
        essential = tuple((i, j) for i, j in row if wires[i] & ~wires[j])
        active.append(essential)
        wires = step(wires, row)
    require(not bad(wires), "projection not sorted")
    exact = {(s, p): a for s, p, a in schedules(P, m)}
    weak = {(s, p) for s, p, a in routes(tuple(active), m)}
    used, capacity = [], Counter()
    for i, mask in incidences.items():
        sign = int(i > max(C))
        # Follow the actual pulse with no cancellation, recording all contacts.
        contacts = []
        u = i
        for t, row in enumerate(z[2:]):
            for a, b in row:
                if u not in (a, b):
                    continue
                v = a+b-u
                if v in C:
                    contacts.append((t, v-r))
                elif (v > max(C)) == bool(sign):
                    u = min(a, b) if sign else max(a, b)
                break
        require(u == (max(C)+1 if sign else r-1), "pulse in wrong position")

        # Keep just the first hit on each admitted word. Here the word
        # denotes physical bits on the central wires in their original order.
        X = inputs(m)
        allowed = (1 << (1 << m))-1
        for j in bits(mask):
            allowed &= (~X[j] if sign else X[j])
        v = X
        remaining = allowed
        effective = []
        for t, row in enumerate(P):
            v = step(v, row)
            for epoch, j in contacts:
                if epoch == t:
                    hit = remaining & (v[j] if sign else ~v[j])
                    if hit:
                        remaining ^= hit
                        effective.append((t, j))
        path = tuple(effective)
        require(remaining == 1 << (0 if sign else (1 << m)-1), "unserved pulse")
        require(mask in exact[sign, path] and (sign, path) in weak, "lost route")
        used.append((sign, path, (mask,)))
        for h, slot in enumerate(path):
            capacity[slot] += 1 << h
        capacity[len(P), sign] += 1 << len(path)
    require(all(v <= 1 << t for (t, j), v in capacity.items()), "path overload")
    require(all(compatible(a, b, len(P)) for a, b in combinations(used, 2)), "conflict")
    return len(used)


def controls(folder):
    for n, name in [(j, str(j)) for j in (5, 7, 9, 11, 13, 15, 17)]+[(17, "eldenk17")]:
        rows = read(folder/(name+".txt"))
        encode(rows, n)
        # Scalar sorting tests are run separately. Check the two-layer
        # transformation on every permitted alternating colouring.
        groups = colours(rows, n)
        counts = [restriction(rows, n, g) for g in groups]
        require(groups and all(z == n//2 for z in counts), "missing control")
        print("Positive", name, "colourings", len(groups), flush=True)


if __name__ == "__main__":
    controls(Path(__file__).resolve().parents[1]/"networks")
