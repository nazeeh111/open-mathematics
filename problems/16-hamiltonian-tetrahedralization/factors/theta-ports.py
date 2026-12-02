"""Check all single-facet boundary contacts in bridgeless two-axis theta chambers."""
from itertools import combinations, product


def facet_graph(m, n):
    """Each rim side has an outer and inner triangle; U,V lie over the common edge."""
    length = m + n
    edges = set()

    def link(a, b):
        edges.add(tuple(sorted((a, b))))

    for i in range(length):
        link(("O", i), ("O", (i + 1) % length))
        link(("O", i), ("I", i))
    for start, stop in ((0, m), (m, length)):
        left, right = ("U", 0), ("V", 0)
        if start:
            left, right = right, left
        chain = [left] + [("I", i) for i in range(start, stop)] + [right]
        for a, b in zip(chain, chain[1:]):
            link(a, b)
    link(("U", 0), ("V", 0))
    adj = {}
    for a, b in edges:
        adj.setdefault(a, set()).add(b)
        adj.setdefault(b, set()).add(a)
    assert all(len(neighbors) == 3 for neighbors in adj.values())
    return adj


def possible(adj, mark):
    """Unused neighbors permitted by simple spanning cycles rooted at mark."""
    witnessed = set()

    def visit(path, seen):
        end = path[-1]
        if len(seen) == len(adj):
            if mark in adj[end]:
                witnessed.update(adj[mark] - {path[1], end})
            return
        for nxt in sorted(adj[end] - seen):
            visit(path + [nxt], seen | {nxt})
            if witnessed == adj[mark]:
                return

    visit([mark], {mark})
    return witnessed


def signature(size):
    """Enumerate terminal path pairings of a 2-by-size strip by joining sectors."""
    ports = tuple(range(4))
    pairs = [((a, b),) for a, b in combinations(ports, 2)]
    unit = set(pairs) - {((0, 1),), ((2, 3),)}
    unit.add(((0, 1), (2, 3)))
    states = unit
    for _ in range(1, size):
        next_states = set()
        for left, right in product(states, unit):
            pieces = [list(pair) for pair in left]
            pieces.extend([[4 + a, 4 + b] for a, b in right])
            used = {v for piece in pieces for v in piece}
            if (1 in used) != (4 in used) or (3 in used) != (6 in used):
                continue
            for a, b in ((1, 4), (3, 6)):
                if a not in used:
                    continue
                first = next(p for p in pieces if a in p)
                second = next(p for p in pieces if b in p)
                if first is second:
                    break
                pieces.remove(first)
                pieces.remove(second)
                pieces.append([v for v in first + second if v not in (a, b)])
            else:
                external = (0, 5, 2, 7)
                next_states.add(tuple(sorted(tuple(sorted(external.index(v) for v in p))
                                             for p in pieces)))
        states = next_states
    return states


def main():
    assert signature(1) < signature(3)
    assert signature(2) == signature(4)
    assert signature(3) == signature(5)
    checks = cases = 0

    def check(m, n, mark):
        nonlocal checks, cases
        adj = facet_graph(m, n)
        unused = possible(adj, mark)
        assert unused == adj[mark], (m, n, mark, adj[mark] - unused)
        cases += 1
        checks += len(unused)

    for m, n in product(range(1, 4), repeat=2):
        if m + n >= 3:
            check(m, n, ("U", 0))
    for left, right, n in product(range(4), range(4), range(1, 4)):
        m = left + 1 + right
        if m + n >= 3:
            for layer in ("O", "I"):
                check(m, n, (layer, left))
    print(f"{cases} marked graphs; all {checks} prescribed contact pairs have a spanning cycle.")


if __name__ == "__main__":
    main()
