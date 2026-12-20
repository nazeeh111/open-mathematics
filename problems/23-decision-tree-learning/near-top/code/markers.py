"""Reproduce the finite pointer assignment, guard and overload arguments.

The test uses small marker lengths and prescribed obstruction masks. It does
not assume that the probabilistic word tables exist at these small scales.
Each vertex is an address prefix, encoded by a leading 1 followed by its bits.
"""
from collections import Counter
from functools import lru_cache
from itertools import product
from random import Random
import json


@lru_cache(None)
def shapes(n):
    if not n:
        return ((),)
    return tuple((a, b) for i in range(n)
                 for a in shapes(i) for b in shapes(n-i-1))


def vertices(tree, root=1):
    todo = [(root, tree)]
    inner, boundary = [], []
    for u, t in todo:
        if t:
            inner.append(u)
            todo.extend(((2*u, t[0]), (2*u+1, t[1])))
        else:
            boundary.append(u)
    return inner, boundary


def path(u, root=1):
    nodes = []
    while u != root:
        assert u > root
        nodes.append(u)
        u >>= 1
    return (root, *reversed(nodes))


def assign(tree, levels, blocked, shift, *, root=1):
    """Return the pointers and names actually prescribed, or fail a check."""
    inner, boundary = vertices(tree, root)
    all_nodes = inner + boundary
    near_top = levels[1:]
    stride = {s: (s//2)**2 for s in near_top}
    assert all(t == 2*s for s, t in zip(levels, levels[1:]))
    assert set(inner) == set(blocked)
    elected = {s: set() for s in levels}
    symbols = {}
    for terminal in boundary:
        nodes = path(terminal, root)
        prev = None
        a = 0
        for s in reversed(levels):
            if s == levels[0]:
                a = len(nodes)-1
            else:
                width = stride[s]
                base = (terminal.bit_length()-shift)//width
                while ((nodes[a].bit_length()-shift)//width < base or
                       s in blocked.get(nodes[a], ())):
                    a += 1
            v = nodes[a]
            assert s not in blocked.get(v, ())
            elected[s].add(v)
            value = "name" if prev is None else prev
            if (v, s) in symbols:
                assert symbols[v, s] == value, "conflicting pointer"
            symbols[v, s] = value
            prev = v

    for terminal in boundary:
        u = terminal
        for s in levels[:-1]:
            dest = symbols[u, s]
            offset = u.bit_length()-dest.bit_length()
            assert 0 <= offset < s*s
            assert u >> offset == dest
            u = dest
        assert symbols[u, levels[-1]] == "name"

    for s in near_top:
        marked = sum(s in mask for mask in blocked.values())
        starts = sum((v.bit_length()-shift) % stride[s] == 0 for v in all_nodes)
        assert len(elected[s]) <= 1+len(elected.get(2*s, ()))+starts+marked

    return sum(s*len(elected[s]) for s in near_top), symbols


def cost_check(tree, levels, blocked, counts, root=1):
    inner, leaves = vertices(tree, root)
    rotations = (levels[-1]//2)**2
    costs = []
    for j in range(rotations):
        cost, symbols = assign(tree, levels, blocked, j, root=root)
        assert len(symbols) <= len(levels)*len(leaves)
        costs.append(cost)
        counts["assignments"] += 1
    # Average over the common shift. Count starts exactly, including root.
    levels_cost = sum(s for s in levels[1:])
    obstructions = sum(s for a in blocked.values() for s in a if s > levels[0])
    shift_cost = sum(s*(rotations//((s//2)**2)) for s in levels[1:])
    assert sum(costs) <= 2*(rotations*(levels_cost+obstructions)
                             + shift_cost*(len(inner)+len(leaves)))
    assert min(costs) * rotations <= sum(costs)
    counts["nonconstant_costs"] += min(costs) < max(costs)
    counts["trees_with_masks"] += 1


def pointers(counts):
    # All ordered trees through three internal vertices, and every nonempty
    # obstruction mask at their inner vertices. All common shifts.
    levels = (1, 2, 4, 8)
    masks = [tuple(v for j, v in enumerate(levels) if (1 << j) & mask)
             for mask in range(1, 1 << len(levels))]
    for n in range(4):
        for tree in shapes(n):
            nodes, _ = vertices(tree)
            for assignment in product(masks, repeat=n):
                cost_check(tree, levels, dict(zip(nodes, assignment)), counts)
    # Deeper offset, full bush and one-sided paths, with another level.
    rng = Random(270049)
    levels += (16,)
    for j in range(72):
        tree = ()
        for _ in range(3+j % 5):
            tree = (tree, tree) if j % 3 == 0 else (tree, ())
        root = rng.randrange(1, 2048)
        inner, _ = vertices(tree, root)
        blocked = {v: rng.sample(levels, rng.randint(1, 5)) for v in inner}
        cost_check(tree, levels, blocked, counts, root)


def checkpoints(counts):
    for w in (1, 2, 4, 8, 16):
        for k in (8*w, 16*w+1, 33*w, 111*w+3):
            h = k//(8*w)
            assert h and 6*w*h <= k
            for i in range(1, 63):
                guarded = max(0, i-1-h)
                for s in range(1, i+8*h+4):
                    counts["guard_tests"] += 1
                    # An overflow is impossible at s unless this necessary
                    # condition on new reads holds.
                    if max(0, s-guarded)*2*w <= k:
                        continue
                    t = 1+h*((s-1-h)//h)
                    assert s >= i + 2*h and i <= t and h <= s-t < 2*h
                    assert (t-1) % h == 0
                    counts["required_checkpoints"] += 1
    for n in range(7):
        for tree in shapes(n):
            for start in range(1, 9):
                root = 1 << (start-1)
                inner, boundary = vertices(tree, root)
                for h in range(1, 5):
                    eligible = {v for v in inner if (v.bit_length()-1) % h == 0 and
                                any(x >> h == v for x in inner)}
                    assert h*len(eligible) <= n
                    for v in boundary:
                        for stop in path(v, root)[:-1]:
                            s = stop.bit_length()
                            if s >= start+2*h:
                                t = 1+h*((s-1-h)//h)
                                assert stop >> (s-t) in eligible
                                counts["emergency_paths"] += 1
    # Adversarial stopping directly before the boundary.
    assert counts["emergency_paths"] > 0


def short_regression(counts):
    """Single-level validity includes the strict cap w*|S| < k."""
    k, w = 24, 4
    height = (k+w-1)//w + 2  # edges after stage q
    path_set = {1 << i for i in range(height+1)}
    cases = [path_set, path_set | {v+1 for v in [1 << (height-1), 1 << height]} |
             {(1 << height)+2, (1 << height)+3}]

    def finite_boundary(s, h):
        if not s:
            return {1}
        return {v for u in s if u.bit_length() <= h
                for v in (2*u, 2*u+1) if v not in s}

    for s in cases:
        # With just the large-tree bound a full path could stay in S.
        assert len(s) <= k and all(u == 1 or u//2 in s for u in s)
        boundary = finite_boundary(s, height)
        assert not path_set.intersection(boundary)
        assert len(boundary) != len(s)+1
        assert not (len(s)*w < k)
        counts["malformed_no_exit_rejected"] += 1

    for n in range(7):
        for tree in shapes(n):
            nodes, _ = vertices(tree)
            s = set(nodes)
            for k in range(1, 27):
                if w*n >= k:
                    continue
                last = (k+w-1)//w+2
                boundary = finite_boundary(s, last)
                assert len(boundary) == len(s)+1
                # Last possible start i=q gives the shortest continuation.
                for leaf in range(1 << last, 2 << last):
                    chain = path(leaf)
                    hits = boundary.intersection(chain)
                    assert len(hits) == 1 and leaf not in s
                    counts["single_level_paths"] += 1


def main():
    if not __debug__:
        raise RuntimeError("enable assertions")
    c = Counter()
    pointers(c)
    checkpoints(c)
    short_regression(c)
    print(json.dumps(c, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
