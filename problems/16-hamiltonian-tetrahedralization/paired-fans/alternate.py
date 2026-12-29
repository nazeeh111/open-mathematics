"""Direct Hamiltonian path tests for the alternating fully marked rim.

Independently construct every dual in the common-triangulation model.
An outside interval is a node adjacent just to its two possible owners.
"""

from functools import cache

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


@cache
def triangulations(boundary):
    if len(boundary) == 2:
        return ((),)
    return tuple(
        left + right + (frozenset((boundary[0], boundary[k], boundary[-1])),)
        for k in range(1, len(boundary)-1)
        for left in triangulations(boundary[:k+1])
        for right in triangulations(boundary[k:])
    )


def network(m, tri):
    core = ([frozenset((i, (i+1) % m, -1, -2)) for i in range(m)]
            if tri is None else [t | {p} for p in (-1, -2) for t in tri])
    adj = [{j for j, y in enumerate(core) if len(x & y) == 3} for x in core]
    for i in range(m):
        ends = set()
        for j in ((i-1) % m, (i+1) % m):
            port = frozenset((-1-i%2, i, j))
            x, = (x for x, t in enumerate(core) if port <= t)
            ends.add(x)
            adj[x].add(len(adj))
        adj.append(ends)
    return adj


def has_path(adj):
    leaves = [i for i, n in enumerate(adj) if len(n) == 1]
    if len(leaves) > 2:
        return False
    end = leaves[-1] if len(leaves) == 2 else None

    @cache
    def extend(x, used):
        if used == (1 << len(adj))-1:
            return True
        if x == end:
            return False
        return any(extend(y, used | (1 << y)) for y in adj[x] if not used >> y & 1)
    return any(extend(i, 1 << i) for i in (leaves[:1] or range(len(adj))))


if __name__ == "__main__":
    for m, number in ((4, 2), (6, 14), (8, 132), (10, 1430)):
        options = triangulations(tuple(range(m)))
        assert len(options) == number
        assert has_path(network(m, None))
        assert not any(has_path(network(m, t)) for t in options)
        print(m, "sides,", number, "common triangulations rejected, axial path verified")
