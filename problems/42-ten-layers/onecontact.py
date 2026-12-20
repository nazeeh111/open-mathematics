"""A necessary two-weight test for a high endpoint used once after the mark."""
from itertools import combinations, product

from controls import run
from earlymax import TYPES, early_tree, propagate
from projections import matchings, require
from suffix import outputs, window

CASES = tuple(f"Single-{i+1}" for i in range(len(TYPES)))


def build(sizes, depth):
    f, stem = early_tree(sizes, depth)
    n = f.n
    m = n//4
    k = n-m

    def choose(a, b):
        group = {i: f.var() for i in range(a, b)}
        f.add(*group.values())
        for x, y in combinations(group.values(), 2):
            f.add(-x, -y)
        return group

    # Positions i,j of the exchange and the two consecutive partners P and C.
    lower, upper = choose(n//2, k), choose(k, n-1)
    first, second = choose(m-1, k), choose(m, k)
    for i in range(k):
        for a, b in combinations([g[i] for g in (first, second, lower) if i in g], 2):
            f.add(-a, -b)
    for i, a in first.items():
        for j in range(n):
            if i != j:
                f.add(-a, -f.edge(f.d-1, i, j))
    words = outputs(n, stem)
    tests = [x for x in words if x.bit_count() in (m, m+1)]
    tests.sort(key=lambda w: (w.bit_count(), window(w, n)[1]-window(w, n)[0], w))
    for x in tests:
        bits = propagate(f, x)
        if x.bit_count() == m:
            for i in range(n):
                f.add(lower.get(i, upper.get(i, -1)), bits[i] if i >= k else -bits[i])
        else:
            for i in range(k):
                f.add(lower.get(i, -1), first.get(i, -1), second.get(i, -1), -bits[i])
            for j in range(k, n):
                f.add(upper.get(j, -1), bits[j])
            for i, p in first.items():
                for j, c in second.items():
                    if i != j:
                        f.add(-p, -c, -bits[i], -bits[j])
    return f, tests, (lower, upper, first, second)


def instance(name):
    f, tests, _ = build(TYPES[CASES.index(name)], 6)
    return f, tuple(range(16)), len(tests)


def small(sizes, tail):
    """Compare the formula and direct output conditions for every marker tuple."""
    f, tests, groups = build(sizes, 2+len(tail))
    planes = [False, True]
    for (t, i, j), variable in f.gates.items():
        require(variable == len(planes), "gate numbering")
        planes.append((i, j) in tail[t])
    for group in groups:
        for v in group.values():
            require(v == len(planes), "marker numbering")
            planes.append(False)
    results = {}
    for x in tests:
        y = x
        left, right = window(x, 8)
        for row in tail:
            y = run(row, y)
            planes.extend(bool(y & (1 << j)) for j in range(left, right))
        results.setdefault(x.bit_count(), set()).add(y)
    require(len(planes) == f.variables+1, "word numbering")
    count = 0
    # Only the marker variables vary. Remove already satisfied clauses.
    markers = set().union(*(g.values() for g in groups))
    pending = []
    for clause in f.clauses:
        if not any(planes[abs(a)] == (a > 0) for a in clause if abs(a) not in markers):
            pending.append([a for a in clause if abs(a) in markers])
    for indices in product(*groups):
        a, b, p, c = indices
        expected = (len(set(indices)) == 4 and all(p not in pair for pair in tail[-1]))
        u, v, w, z = [1 << i for i in indices]
        choices = {192, 192 ^ u ^ v}
        allowed = {r | m for r in choices for m in (w, z)}
        allowed.add(192 | u)
        expected &= results[2] <= choices and results[3] <= allowed
        active = {g[j] for g, j in zip(groups, indices, strict=True)}
        ok = all(any((abs(x) in active) == (x > 0) for x in clause)
                 for clause in pending)
        require(ok == expected, "marker clauses disagree with direct evaluation")
        count += ok
    return count


def audit():
    for sizes in ((1, 1), (2,), (-2,)):
        trials = 0
        for row in matchings(list(range(8))):
            if (6, 7) in row:
                require(small(sizes, (row,)) == 0, "unexpected three-layer example")
                trials += 1
        require(trials == 76, "three-layer tests")
    positive = (((0, 1), (2, 3), (4, 5), (6, 7)),
                ((0, 2), (1, 3), (4, 6)),
                ((0, 1), (2, 3), (4, 5)),
                ((0, 2), (1, 6), (3, 5)))
    require(small((1, 1), positive) > 0, "missing six-layer example")
    print("Single-contact controls passed for all marker choices on eight wires.",
          flush=True)


if __name__ == "__main__":
    audit()
