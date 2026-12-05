"""Test the five attachment ports of a stacked tip with two interior spokes."""

from itertools import combinations, pairwise


def faces(words):
    return [frozenset(word) for word in words.split()]


PORTS = faces("Acy Bcy ABv Ayv Byv")
ROOF = [face | {"x"} for face in PORTS]
PAIR = faces("ABcy AByv")
FAN = faces("ABcv Aycv Bycv")


def interval_patterns(ports):
    """Partition the named ports into unoriented intervals of size one or two."""
    if not ports:
        yield ()
        return
    first, *rest = ports
    for tail in interval_patterns(rest):
        yield ((first,), *tail)
    for i, other in enumerate(rest):
        for tail in interval_patterns(rest[:i] + rest[i + 1 :]):
            yield ((first, other), *tail)


def path_exists(cells, intervals):
    adj = [set() for _ in cells]

    def link(a, b):
        adj[a].add(b)
        adj[b].add(a)

    for i, j in combinations(range(len(cells)), 2):
        if len(cells[i] & cells[j]) == 3:
            link(i, j)
    for interval in intervals:
        ends = []
        for port in interval:
            (host,) = (i for i, c in enumerate(cells) if PORTS[port] <= c)
            ends.append(len(adj))
            adj.append(set())
            link(ends[-1], host)
        for a, b in pairwise(ends):
            link(a, b)

    def extend(last, unseen):
        return not unseen or any(extend(v, unseen - {v}) for v in adj[last] & unseen)

    nodes = set(range(len(adj)))
    return any(extend(v, nodes - {v}) for v in nodes)


if __name__ == "__main__":
    failures = []
    tested = 0
    for n in range(6):
        for used in combinations(range(5), n):
            for intervals in interval_patterns(used):
                tested += 1
                if path_exists(ROOF, intervals) and not any(
                    path_exists(fill, intervals) for fill in (PAIR, FAN)
                ):
                    failures.append(intervals)
    assert failures == [
        ((0,), (2, 4), (3,)),
        ((0, 3), (2,), (4,)),
        ((1,), (2, 3), (4,)),
        ((1, 4), (2,), (3,)),
    ]
    assert all(len(p) == 3 for p in failures)
    print(f"{tested} five-port patterns; exactly four lose all paths in both fillings.")
    print(*failures, sep="\n")
