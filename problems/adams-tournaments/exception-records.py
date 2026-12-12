"""Finite controls for the cut comparison with deleted vertices.

One check enumerates all paths and all reversals in tiny tournaments.
Another exercises the map on a marked configuration at the actual threshold.
No asymptotic or general assertion is inferred from these tests.
"""
from collections import Counter
from itertools import combinations, permutations
from math import factorial


def ordered(p, a, b):
    side = [int(v < a) for v in p if v < a+b]
    return side == sorted(side)


def controls(n, a, b, samples):
    labels = range(n)
    pairs = list(combinations(labels, 2))
    tests = counts = split = same = both = moved = 0
    for seed in range(samples):
        # Successive multiples of a fixed odd number, taking one bit per pair.
        code = seed * 0x19b579
        g = {e if code >> i & 1 else e[::-1] for i, e in enumerate(pairs)}
        F = {(v, u) for v, u in g if a <= v < a+b and u < a}
        if not F:
            continue

        def before_after(arcs):
            def visit(root, u, left):
                result = int((u, root) in arcs)
                for v in left:
                    if (u, v) in arcs:
                        result += visit(root, v, left-{v})
                return result
            return sum(visit(i, i, set(range(i+1, n))) for i in labels)

        def join(i, j):
            return i < a and a <= j < a+b

        delta = sum(before_after(g-{e} | {e[::-1]}) - before_after(g) for e in F)
        actual = missed = gain = 0
        observed = Counter()
        for size in range(2, n+1):
            for p in permutations(labels, size):
                if p[0] != min(p):
                    continue
                edges = list(zip(p, p[1:]+p[:1]))
                wrong = [e for e in edges if e not in g]
                if any(e[::-1] not in F for e in wrong):
                    continue
                steps = sum(e in F for e in edges)
                cuts = [i for i, e in enumerate(edges) if join(*e)]
                if not cuts:
                    missed += steps
                    continue
                if not wrong:
                    actual += steps
                elif len(wrong) == 1:
                    gain += 1
                assert steps >= max(0, len(cuts)-(n-a-b))
                observed[len(cuts)] += 1
        assert delta+len(F) == gain-actual-missed
        tests += 1

        # Generate the unordered records in a different way, by disjoint
        # packing of words. Restore all original labels after splitting.
        def paths(p):
            if p[-1] < a:
                yield p
            for v in labels:
                if v not in p and (p[-1], v) in g and not join(p[-1], v):
                    yield from paths(p+(v,))

        pool = [p for v in range(a, a+b) for p in paths((v,))]
        recovered = set()
        for k in range(1, a+1):
            level = 0
            for record in combinations(pool, k):
                seen = {i for p in record for i in p}
                if len(seen) != sum(map(len, record)):
                    continue
                counts += 1
                level += 1
                plain, links = [], []
                for p in record:
                    h = [i for i, v in enumerate(p) if v < a+b]
                    start = 0
                    for i, j in zip(h, h[1:]):
                        if join(p[i], p[j]):
                            assert j > i+1
                            plain.append(p[start:i+1])
                            links.append(p[i:j+1])
                            start = j
                    plain.append(p[start:])
                split += bool(links)
                assert len(plain) == k+len(links)
                key = tuple(sorted(plain)), tuple(sorted(links))
                assert key not in recovered
                recovered.add(key)
                assert all(ordered(p, a, b) for p in plain)
                restored = list(plain)
                for link in links:
                    p = next(w for w in restored if w[-1] == link[0])
                    q = next(w for w in restored if w[0] == link[-1])
                    assert p != q
                    restored.remove(p)
                    restored.remove(q)
                    restored.append(p+link[1:-1]+q)
                assert sorted(restored) == sorted(record)

                # Try every eligible new step. At most one direct F step
                # can occur in a word. The prescribed ends must survive.
                for v, u in F:
                    prefix = next((w for w in plain if v in w), ())
                    suffix = next((w for w in plain if u in w), ())
                    i = prefix.index(v)+1 if prefix else 0
                    j = suffix.index(u) if suffix else 0
                    if (prefix and not a <= prefix[i] < a+b) or (suffix and suffix[j-1] >= a):
                        continue
                    out = [p for p in plain if p not in (prefix, suffix)]
                    out.append((prefix[:i] or (v,))+(suffix[j:] or (u,)))
                    if prefix and prefix == suffix:
                        same += 1
                        out.append(prefix[i:j])
                    else:
                        both += bool(prefix and suffix)
                        if prefix:
                            out.append(prefix[i:])
                        if suffix:
                            out.append(suffix[:j])
                    assert len(out) == len(plain)+1
                    assert all(p and ordered(p, a, b) and a <= p[0] < a+b and p[-1] < a
                               and all(e in g for e in zip(p, p[1:])) for p in out)
                    assert {p[0] for p in plain} <= {p[0] for p in out}
                    assert {p[-1] for p in plain} <= {p[-1] for p in out}
                    assert sum(map(len, out)) == len({v for p in out for v in p})
                    moved += 1
            assert observed[k] == level*factorial(k-1)
    print("order", n, "positive cuts", tests, "records", counts, "split", split)
    print("new steps", moved, "same path", same, "different paths", both)


def full_size():
    # A and B have q vertices each, with B_i -> A_i the entire backward
    # matching. Unused indices are never materialized. X has six letters.
    r, d = 6, 1
    m, q = 32*(d+r), 5120*(d+r)**2
    A = lambda i: (0, i)
    B = lambda i: (1, i)
    X = lambda i: (2, i)

    def beats(u, v):
        (side, i), (part, j) = u, v
        if side == part:
            return i < j
        if side > part:
            return not beats(v, u)
        if part == 1:
            return i != j
        if side == 0:
            return j in (2, 3) or (i, j) in ((0, 0), (2, 4))
        return not (j == 0 or (i, j) in ((0, 2), (2, 3), (1, 5)))

    # The connections include a loop and a two-cycle of prescriptions.
    data = [(0, (0, 1, 2), 0), (1, (3,), 2), (2, (4, 5), 1)]
    for i, w, j in data:
        assert beats(A(i), X(w[0])) and beats(X(w[-1]), B(j))
        assert all(beats(X(x), X(y)) for x, y in zip(w, w[1:]))
    L = {x for x in range(r) if sum(beats(A(i), X(x)) for i in range(m)) >= m//4}
    R = {x for x in range(r) if sum(beats(X(x), B(i)) for i in range(m)) >= m//4}
    assert L == {2, 3} and R == {0}
    # Left [0], right [2] and [3], individual [1], [4] and [5].
    for turn in range(m-3):
        spare = [3+(turn+t) % (m-3) for t in range(6)]
        u, v, w, x, y, z = spare
        words = [(B(v), A(v), X(2), B(0), A(0), X(0), B(u), A(u)),
                 (B(w), A(w), X(3), B(2), A(2)),
                 (B(x), X(1), A(x)), (B(y), X(4), A(y)), (B(z), X(5), A(z))]
        words.extend((B(i), A(i)) for i in range(m) if i not in [0, 2]+spare)
        assert len(words) == m-3 and all(all(beats(i, j) for i, j in zip(p, p[1:]))
                                       for p in words)
        letters = [i for p in words for i in p]
        assert len(letters) == len(set(letters)) == 2*m+r
        assert all(all(i[0] or j[0] != 1 for i, j in zip(p, p[1:])) for p in words)
        assert sorted((i[1], j[1]) for p in words
                      for i, j in zip(p, p[1:]) if i[0] == 1 and j[0] == 0) == [
                          (i, i) for i in range(m) if i not in (x, y, z)]
    print("implicit matching size", q, "exceptional", r, "paths", m,
          "restored", m-3, "choices checked", m-3)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without optimization")
    controls(7, 2, 3, 32)
    controls(8, 3, 3, 12)
    full_size()
