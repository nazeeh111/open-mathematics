"""Compare the cancellation formula with every ordinary choice of diagonals.

A singleton in the test data has a mate outside the cap. Outside pairs with
neither end on the cap are irrelevant. No geometric realizability of the
supplied ear certificates is needed for this combinatorial check.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations


@lru_cache(None)
def triangulations(i, j):
    if i+1 == j:
        return ((),)
    return tuple(a+b+((i, k, j),) for k in range(i+1, j)
                 for a in triangulations(i, k) for b in triangulations(k, j))


def partial(slots):
    """All local matchings with absent, outside and internal contacts."""
    if not slots:
        yield ()
        return
    a, *tail = slots
    for q in partial(tail):
        yield q
        yield ((a,),)+q
    for i, b in enumerate(tail):
        for q in partial(tail[:i]+tail[i+1:]):
            yield ((a, b),)+q


def subsets(items):
    for i in range(len(items)+1):
        yield from combinations(items, i)


def loops(n, links):
    """Count cycles in a multigraph of maximum degree two, including loops."""
    parent = list(range(n))
    degrees = [0]*n

    def root(v):
        while v != parent[v]:
            v = parent[v]
        return v

    result = 0
    for i, j in links:
        degrees[i] += 1
        degrees[j] += 1
        a, b = root(i), root(j)
        if a == b:
            result += 1
        else:
            parent[a] = b
    assert max(degrees) <= 2
    return result


class Cap:
    def __init__(self, d, triangles):
        self.d = d
        self.n = d-2
        self.outer = [None]*d
        internal = {}
        self.diags = []
        for h, t in enumerate(triangles):
            for i, j in combinations(t, 2):
                if i+1 == j:
                    self.outer[i] = h
                elif i == 0 and j == d-1:
                    self.outer[j] = h
                elif (i, j) in internal:
                    self.diags.append((internal.pop((i, j)), h))
                else:
                    internal[i, j] = h
        assert not internal and len(self.diags) == d-3 and None not in self.outer
        color = [None]*self.n
        color[self.n-1] = 0
        for i, j in reversed(self.diags):
            assert color[i] is None and color[j] is not None
            color[i] = 1-color[j]
        self.checker = {tuple(color[i] ^ c for i in self.outer) for c in (0, 1)}
        self.ears = {(i, j) for i, j in combinations(range(d), 2)
                     if self.outer[i] == self.outer[j]}

    def check(self, exterior, stats):
        d = self.d
        occupied = {i for a in exterior for i in a}
        pairs = tuple(a for a in exterior if len(a) == 2)
        forced = [e for e in self.ears if set(e) <= occupied]
        k = len(occupied)
        h = len(pairs)
        m = len(exterior)

        # Recover the individual forced cycles on the contact labels.
        # Each stored cycle has a tuple of ears and its set of labels.
        graph = [set() for i in range(d)]
        for i, j in list(pairs)+forced:
            graph[i].add(j)
            graph[j].add(i)
        cycles = []
        seen = set()
        for v in range(d):
            if v in seen:
                continue
            component = {v}
            queue = [v]
            for i in queue:
                for j in graph[i]-component:
                    queue.append(j)
                    component.add(j)
            seen |= component
            in_forest = tuple(e for e in forced if e[0] in component)
            on_exterior = sum(1 for e in pairs if e[0] in component)
            if on_exterior + len(in_forest) == len(component):
                cycles.append((in_forest, component))
        c = len(cycles)
        assert c == loops(d, list(pairs)+forced)
        ears = tuple(e for E, _ in cycles for e in E)
        results = {}
        for changes in subsets(ears):
            if any(sum(1 for e in E if e in changes) > 1 for E, _ in cycles):
                continue
            # Model a geometric substitution literally on the channels.
            # At an ordinary doubled edge we remove the exterior pair.
            # At a switch choose either old contact for the base channel.
            # The other stays on the original node and requires its parent.
            doubles = [e for e in changes if e in pairs]
            split = [e for e in changes if e not in pairs]
            killed = {i for e in doubles for i in e}
            ordinary_pairs = [e for e in pairs if e not in doubles]
            changed = {i for a in changes for i in a}
            bits = tuple(int(i in occupied-changed) for i in range(d))
            unused = [len(E) for E, _ in cycles if not set(E).intersection(changes)]
            answers = []
            for which in range(1 << len(split)):
                owner = self.outer[:]
                active = occupied-killed
                split_cells = set()
                for i, e in enumerate(split):
                    t = e[(which >> i) & 1]
                    split_cells.add(owner[t])
                    owner[t] = self.n+i
                channels = [(owner[i], owner[j]) for i, j in ordinary_pairs]
                degree = [0]*self.n
                for v in active:
                    if owner[v] < self.n:
                        degree[owner[v]] += 1
                possibilities = []
                for selected in subsets(self.diags):
                    deg = degree[:]
                    for i, j in selected:
                        deg[i] += 1
                        deg[j] += 1
                    if min(deg) < 1 or max(deg) > 2:
                        continue
                    if any(deg[j] != 2 for j in split_cells):
                        continue
                    z = loops(self.n+len(split), list(selected)+channels)
                    ends = deg.count(1)+len(split)
                    assert (ends+k-2*h) % 2 == 0
                    change = (ends+k-2*h)//2-m
                    possibilities.append((z, change))
                best = min(possibilities, default=None)
                assert (best is None) == (bits in self.checker)
                answers.append(best)
            assert len(set(answers)) == 1
            results[frozenset(changes)] = (bits, answers[0], sum(unused))

        # Choose one ear for each designated cycle. For each such
        # designation we may carry out any subset of the listed changes.
        for eligible, (bits, _, _) in results.items():
            stats["states"] += 1
            r = len(eligible)
            best = min((answer for S, (_, answer, _) in results.items()
                        if S <= eligible and answer is not None), default=None)
            extra = int(bits in self.checker)
            if extra and not r:
                assert best is None
                stats["infeasible"] += 1
                continue
            assert best is not None and best[0] == c-r+extra
            for S, (_, answer, b) in results.items():
                if S <= eligible and len(S) == r-extra:
                    assert answer is not None and answer[0] == best[0]
                    assert 3*answer[1] <= d-1-2*k+h-b
            stats["positive"] += int(r > 0)
            stats["with switch"] += int(any(e not in pairs for e in eligible))
            stats["put back one"] += extra
            stats["cycle free"] += int(best[0] == 0)

def main():
    stats = Counter()
    for d in range(4, 8):
        diagrams = triangulations(0, d-1)
        for triangles in diagrams:
            cap = Cap(d, triangles)
            for exterior in partial(list(range(d))):
                cap.check(exterior, stats)
        print(d, "sides", len(diagrams), "triangulations")
    assert stats == {"states": 107368, "positive": 21886, "infeasible": 1489,
                     "cycle free": 86159, "put back one": 1253, "with switch": 5408}
    for k in sorted(stats):
        print(k, stats[k])


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O or -OO.")
    main()
