"""Exhaustive signed face checks. Python 3.10+, run with assertions enabled."""

from collections import Counter, defaultdict
from itertools import combinations

from windows import boundary, faces, positives, windows


def fillings(w, domains):
    """An oriented simplex is identified by its actual vertices and a sign."""
    idx = {f: j for j, f in enumerate(combinations(w.ground, 3))}
    half = len(idx)

    def slot(f, s):
        return 1 << (idx[f] + (half if s < 0 else 0))

    table = defaultdict(list)
    for c, choices in domains.items():
        for s in choices:
            if s:
                sides = [slot(f, d) for f, d in faces(c, s)]
                q = sum(sides)
                for side in sides:
                    table[side].append((c, s, q))
    cap = (1 << half) - 1
    outer = sum(slot(f, -s) for f, s in w.wall.items())
    stack = {}

    def go(used):
        reverse = (used >> half) | ((used & cap) << half)
        pending = reverse & ~used
        if not pending:
            yield tuple(stack.items())
            return
        best = None
        while pending:
            i = pending & -pending
            pending ^= i
            options = [
                (c, s, mask)
                for c, s, mask in table[i]
                if not (used & mask) and c not in stack
            ]
            if not options:
                return
            if best is None or len(options) < len(best):
                best = options
        for c, s, mask in best:
            stack[c] = s
            yield from go(used | mask)
            del stack[c]

    yield from go(outer)


def graph(cells, marks):
    n = len(cells)
    neighbors = [set() for _ in range(n + 2)]
    simplices = [set(c) for c, _ in cells]

    def add(i, j):
        neighbors[i].add(j)
        neighbors[j].add(i)

    for i, j in combinations(range(n), 2):
        if len(simplices[i] & simplices[j]) == 3:
            add(i, j)
    for i, f in enumerate(marks):
        (owner,) = [k for k, c in enumerate(simplices) if c.issuperset(f)]
        add(n + i // 2, owner)
    return neighbors


def force(g):
    """Return the reason for failure, or None if this quick test is inconclusive."""
    adj = [r.copy() for r in g]
    while True:
        if any(len(r) < 2 for r in adj):
            return "degree"
        chosen = {i for i, r in enumerate(adj) if len(r) == 2}
        if any(len(r & chosen) > 2 for r in adj):
            return "conflict"
        remove = {
            (i, j)
            for i, r in enumerate(adj)
            if len(r & chosen) == 2
            for j in r - chosen
        }
        if not remove:
            break
        for i, j in remove:
            adj[i].discard(j)
            adj[j].discard(i)
    seen, todo = set(), {0}
    while todo:
        seen |= todo
        todo = set.union(*(adj[i] for i in todo)) - seen
    if len(seen) != len(adj):
        return "disconnected"
    return None


def has_cycle(g):
    """Check the original graph, including graphs rejected by the quick test."""
    start = len(g) - 1

    def visit(i, remain):
        if not remain:
            return start in g[i]
        return any(visit(j, remain - {j}) for j in g[i] & remain)

    return visit(start, set(range(start)))


def census(w, domains, callback=None):
    hist, reject, seen = Counter(), Counter(), set()
    for cells in fillings(w, domains):
        label = frozenset(cells)
        assert label not in seen
        seen.add(label)
        assert len(dict(cells)) == len(cells) and boundary(cells) == w.wall
        neighbors = graph(cells, w.marks)
        assert not has_cycle(neighbors)
        hist[len(cells)] += 1
        reject[force(neighbors)] += 1
        if callback:
            callback(cells)
    return hist, reject


def main():
    data = windows()
    positives(data)
    expected = dict(zip("QRSTUVW", [22, 22, 89, 94, 200, 214, 1219]))
    for name, size in expected.items():
        w = data[name]
        d, _ = w.propagate(w.exception)
        hist, why = census(w, d)
        count = sum(hist.values())
        assert count == size
        print(
            name,
            sum(s != 0 for D in d.values() for s in D),
            "oriented candidates,",
            count,
            "completions,",
            dict(why),
        )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    main()
