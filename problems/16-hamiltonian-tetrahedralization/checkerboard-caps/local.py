"""Finite audits of the local graph arguments, independent of the coordinates."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product

if not __debug__:
    raise RuntimeError("The checks require assertions.")


def subsets(items):
    for i in range(len(items) + 1):
        yield from combinations(items, i)


@lru_cache(None)
def polygons(vertices):
    if len(vertices) == 2:
        return ((),)
    result = []
    for i in range(1, len(vertices) - 1):
        t = (vertices[0], vertices[i], vertices[-1])
        for a in polygons(vertices[:i + 1]):
            for b in polygons(vertices[i:]):
                result.append((t,) + a + b)
    return tuple(result)


def paths(edges, terminals):
    """Recover the pairing on terminal labels in a degree-two selection."""
    adj = defaultdict(list)
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    assert all(len(adj[x]) == 1 for x in terminals)
    seen = set()
    result = set()
    for x in terminals:
        if x in seen:
            continue
        j = x
        while True:
            assert j not in seen
            seen.add(j)
            q = [t for t in adj[j] if t not in seen]
            if not q:
                break
            j, = q
        assert j in terminals and j != x
        result.add(frozenset((x, j)))
    assert seen == set(adj)
    return result


def one_word(triangles, color, owners, side, choice):
    # Keep the root index and introduce two further nodes for the flip.
    n = len(triangles)
    m = n + 2
    root, = owners[side]
    beta = color[root]
    new = (root, n, n + 1)
    incident = [e for e in combinations(triangles[root], 2) if e != side]
    base = set(range(n)) - {root}
    base.add(n + 1)

    def redirect(i, f):
        return i if i != root else new[incident.index(f)]

    marked = {f for f, pair in owners.items() if len(pair) == 1 and color[pair[0]]}
    fixed = [(f, redirect(owners[f][0], f)) for f in marked - {side}]
    if beta:
        fixed.append((side, new[choice]))
    else:
        fixed.extend((("D0", new[(choice + 1) % 3]), ("D1", new[(choice + 2) % 3])))
    links = list(combinations(new, 2))
    for f, pair in owners.items():
        if len(pair) == 2:
            links.append(tuple(redirect(i, f) for i in pair))

    valid = []
    for selected in subsets(links):
        deg = Counter(x for _, x in fixed)
        for a, b in selected:
            deg[a] += 1
            deg[b] += 1
        if all(deg[i] == 2 or (deg[i] == 1 and i in base) for i in range(m)):
            valid.append((selected, [i for i in base if deg[i] == 1]))
    (selected, exits), = valid
    assert 3 * (len(exits) - len(marked)) == 2 * (m - 3 - 2 * len(marked) + 3 * beta)
    loose = {p for p, _ in fixed}
    end_edges = [(("base", i), i) for i in exits]
    actual = paths(fixed + list(selected) + end_edges, loose | {p for p, _ in end_edges})
    predicted = set()
    for i, t in enumerate(triangles):
        f = [s for s in combinations(t, 2) if s in marked]
        if len(f) != 2:
            continue
        if i != root or (choice < 2 and incident[choice] in f):
            predicted.add(frozenset(f))
    if not beta:
        predicted.add(frozenset(("D0", "D1")))
    assert {pair for pair in actual if pair <= loose} == predicted


def words():
    count = 0
    for m in range(4, 9):
        for triangles in polygons(tuple(range(m))):
            owner = defaultdict(list)
            for i, t in enumerate(triangles):
                for f in combinations(t, 2):
                    owner[f].append(i)
            adj = defaultdict(list)
            boundary = []
            for f, pair in owner.items():
                if len(pair) == 1:
                    boundary.append(f)
                else:
                    a, b = pair
                    adj[a].append(b)
                    adj[b].append(a)
            assert len(boundary) == m
            for first in (0, 1):
                color = {0: first}
                stack = [0]
                while stack:
                    node = stack.pop()
                    for y in adj[node]:
                        if y not in color:
                            color[y] = 1 - color[node]
                            stack.append(y)
                for side, choice in product(boundary, range(3)):
                    one_word(triangles, color, owner, side, choice)
                    count += 1
    print("Checkerboard tests", count)


def partitions(ports):
    """All ways to group the given ports into singletons and pairs."""
    if not ports:
        yield ()
        return
    x, *rest = ports
    for p in partitions(rest):
        yield ((x,),) + p
    for i, y in enumerate(rest):
        for p in partitions(rest[:i] + rest[i + 1:]):
            yield ((x, y),) + p


def minimum(groups, local):
    # Two old owners, three labels on each. A new owner gets one of each.
    owner = [0, 0, 0, 1, 1, 1] if local == 2 else [0, 1, 2, 0, 1, 2]
    edges = list(combinations(range(local), 2))
    edges += [(local + i, owner[p]) for i, group in enumerate(groups) for p in group]
    n = local + len(groups)
    for retained in range(min(len(edges), n - 1), -1, -1):
        for selected in combinations(edges, retained):
            degree = [0] * n
            label = list(range(n))
            for x, y in selected:
                degree[x] += 1
                degree[y] += 1
                if label[x] == label[y] or degree[x] > 2 or degree[y] > 2:
                    break
                a, b = label[x], label[y]
                label = [a if z == b else z for z in label]
            else:
                return n - retained
    raise AssertionError("empty forest should work")


def flips():
    count = 0
    for ports in subsets(tuple(range(6))):
        for groups in partitions(ports):
            assert abs(minimum(groups, 2) - minimum(groups, 3)) <= 1
            count += 1
    print("Flip comparisons", count)


def middle():
    # Enumerate degree-two patterns even when a cycle might occur.
    internal = "01 12 34 45 03 14 25 0L LC C1 CR R2 CU UV V4".split()
    outside = "0a 3b 2c 5d".split()
    tests = 0
    for deleted, target in [("", 1), ("5", 1), ("2", 1), ("2R", 0)]:
        active = sorted(set("012345LCRUV") - set(deleted))
        links = [e for e in internal + outside if set(e) & set(active)]
        choices = 0
        for state in subsets(links):
            degree = Counter("".join(state))
            if any(degree[x] > 2 for x in active):
                continue
            if sum(2 - degree[x] for x in active) > target:
                continue
            choices += 1
            assert "3b" in state and "0a" not in state
            if deleted == "5":
                assert "25" not in state and "45" not in state
            else:
                assert "5d" in state and "25" in state
        assert (not choices) == (not deleted)
        tests += choices
    print("Middle-block patterns after a loss", tests)


if __name__ == "__main__":
    middle()
    flips()
    words()
