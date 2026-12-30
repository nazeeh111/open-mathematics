"""Check the rank tree and exposed returns directly on cell orders.

The input is the signed order of the two ranks in each column. A straight
step's *ordinal* starts at one here, as in the eighteen-column example.
The value of cut k is read after k straight steps, before any subsequent
turns. Run k lies between ordinals k and k+1.
"""
from collections import defaultdict

from cancellation import check_weave
from chain_example import wind
from closure import ORDER_32, ORDER_46, ORDER_136
from counterexamples import interior
from excursions import children
from returns import ORDER_54, ORDER_56, read
from shortcuts import alternates
from wide_example import insert_copy
from windows import ORDER


TEN = (10, 1, -1, -10, -9, -2, -3, -8, 8, 3, -5, -6, 6, 5, 4, 7, -7, -4, 2, 9)
EIGHTEEN = (
    -1, -3, -5, -14, 14, 11, -11, -8, 8, 5, -16, 16,
    3, -18, 18, 1, 2, 17, -17, 4, 9, -9, -10, 10,
    15, -15, 6, 7, -7, -12, 12, 13, -13, -6, -4, -2,
)


class Cuts:
    def __init__(self, path):
        self.path = path
        path.check_core()
        self.steps = list(path.charge)
        self.size = len(self.steps)
        self.at = [0] + [x+1 for x in self.steps]
        self.w = [tuple(wind(path, i, x) for i in self.steps) for x in self.at]
        self.upper = [tuple(a-b for a, b in zip(row, row[1:])) for row in self.w]
        self.lower = [tuple(v-(t == k) for t, v in enumerate(row, 1))
                      for k, row in enumerate(self.upper)]
        self.starts = [k for k in range(1, self.size) if not any(self.lower[k])]
        self.check_tree()

    def check_tree(self):
        # Compute the rank scan independently, without the forest.
        path = self.path
        root = (0,) * (self.size-1)
        graph = defaultdict(set)
        for r in range(1, self.size):
            a, b = self.lower[r], self.upper[r]
            assert b != root
            graph[a].add(b)
            graph[b].add(a)
        seen = {root}
        queue = [root]
        for x in queue:
            for y in graph[x] - seen:
                queue.append(y)
                seen.add(y)
        assert len(seen) == self.size == len(graph)

        walls = []
        for r, (left, right) in enumerate(zip(self.steps, self.steps[1:]), 1):
            for i in range(left+1, right+1):
                a, b = path.intervals[i]
                walls.extend(((a, r, path.direction[i]), (b, r, -path.direction[i])))
        count = list(root)
        for _, r, delta in sorted(walls):
            assert tuple(count) == (self.lower if delta > 0 else self.upper)[r]
            count[r-1] += delta
            assert tuple(count) == (self.upper if delta > 0 else self.lower)[r]
        assert tuple(count) == root
        for row in self.upper[1:-1]:
            assert all(row[k-1] in (0, 1) for k in self.starts)
            assert sum(row[k-1] for k in self.starts) == 1
        if all(len(d) != 1 for d in path.desc.values()):
            assert len(self.starts) >= 2

    def blockers(self, i, j):
        # Physical step indices. Compare both proposed hinges against
        # both rows on their page, keeping only exterior hinges.
        path = self.path
        assert i < j and i % 2 == j % 2
        new = [(z[i], z[j+1]) for z in path.rows]
        assert not alternates(*new)
        return {k for k in range(i % 2, path.n-1, 2) if not i <= k <= j
                if any(alternates(a, (z[k], z[k+1])) for a in new for z in path.rows)}

    def branches(self, i, j):
        # Independently predict which steps obstruct the new hinges.
        path = self.path
        parent = {x: p for p in self.steps for x in children(path, p)}

        def group(a):
            return a if path.direction[a] == 1 else parent[a]

        p = group(i)
        assert p == group(j) and path.charge[i] == -path.charge[j]
        kids = children(path, p)
        if p in (i, j):
            roots = kids - {i, j}
        else:
            def position(q):
                # Project onto the arm at column p.
                a = q if path.contains(p, q) else q+1
                assert path.contains(p, a)
                return path.intervals[a][0]

            a, b = sorted((position(i), position(j)))
            roots = {q for q in kids if a <= position(q) <= b}
        inside = set(roots)
        for q in roots:
            inside.update(path.desc[q])
        return {k for k in inside if not i <= k <= j}

    def returns(self):
        for k in self.starts:
            where = [x for x in range(1, self.size) if self.upper[x] == self.upper[k]]
            for a, b in zip(where, where[1:]):
                if a+1 == b:
                    continue
                assert k <= a or k >= b
                assert self.w[a] == self.w[b]
                assert self.w[a+1] == self.w[b-1]
                assert len(set(self.w[a][a:b])) == 1
                i, j = self.steps[a], self.steps[b-1]
                blocked = self.blockers(i, j)
                assert blocked == self.branches(i, j)
                if blocked:
                    continue
                if self.path.direction[i] != self.path.direction[j]:
                    start = self.w[a][a:b]
                    assert all(self.w[t][a:b] != start for t in range(a+1, b))
                    assert self.path.height[j] == self.path.height[i]+1
                    assert interior(self.path, i, j) == 0
                yield k, a+1, b


def check():
    ten = Cuts(read(TEN, -1))
    assert ten.path.bits == "0000010111101010111101110010"
    assert ten.steps == [0, 2, 3, 5, 6, 8]
    assert ten.starts == [5]
    assert ten.w[1:4] == [(0, 0, 0, 0, 0, -1), (0, 1, 0, 0, 0, -1),
                          (0, 1, 1, 0, 0, -1)]
    assert ten.w == ten.w[::-1]

    a = Cuts(read(EIGHTEEN))
    assert a.steps == list(range(5)) + list(range(6, 17))
    assert a.starts == [1, 2]
    labels = list(dict.fromkeys(a.upper))
    assert "".join("OABCDE"[labels.index(v)] for v in a.upper) == "OABCDEDCCDEEDCBAO"
    assert list(a.returns()) == [(1, 2, 15), (2, 3, 14)]
    assert all(len(a.path.desc[i]) != 1 for i in a.steps)
    ordinals = [(1, 16), (2, 15), (3, 14), (4, 7), (5, 6), (8, 13), (9, 12), (10, 11)]
    assert not check_weave(a.path, [(a.steps[i-1], a.steps[j-1]) for i, j in ordinals])
    print("The ten- and eighteen-column rank trees and the perfect matching agree.")
    for order in (ORDER, ORDER_32, ORDER_46, ORDER_54, ORDER_56, ORDER_136, insert_copy()):
        cuts = Cuts(read(order))
        joins = list(cuts.returns())
        print(f"Width {cuts.path.n}. Interior starts {cuts.starts}. Direct returns {len(joins)}.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check()
