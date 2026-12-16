"""Independent finite incidence, symmetry, and sign checks for the gluing table."""

from collections import Counter
from itertools import combinations, product

from geometry import catalog, det, digits, initial, outer, pattern, project, renamed, sign
from obstruction import WITNESS


def indices(word):
    return tuple(sorted(word))


def parity(word):
    return (-1) ** sum(a > b for a, b in combinations(word, 2))


def known(k):
    """Each original cell and each quadruple containing an exterior triangle."""
    P = WITNESS[:4+k]
    table = {t: sign(det(P, *t)) for t in combinations(range(len(P)), 4)}
    surf = outer(initial(k), table)
    fixed = {c: d for c, d in table.items()
             if c in initial(k) or any(f in surf for f in combinations(c, 3))}
    assert all(fixed.values())
    return table, surf, fixed


def circuit_states(k):
    """All completions satisfying three-term determinant sign constraints.

    This produces a superset of the realizable types. A zero product is legal
    precisely when the nonzero terms include both signs or there are no such terms.
    """
    table, surf, chi = known(k)
    todo = sorted(table.keys() - chi.keys(), key=lambda f: (sum(i >= 4 for i in f), f))
    rules = {t: [] for t in todo}

    def signed(points):
        return indices(points), parity(points)

    for W in combinations(range(4+k), 6):
        for e in combinations(W, 2):
            a, b, c, d = sorted(set(W) - set(e))
            equation = [signed(e + p) for p in
                        [(a,b), (c,d), (a,c), (d,b), (a,d), (b,c)]]
            pending = [u for u in todo if u in [t for t, _ in equation]]
            if pending:
                rules[pending[-1]].append(equation)

    def consistent(eq):
        a, b, c, d, e, f = (chi[t]*s for t, s in eq)
        terms = {a*b, c*d, e*f}
        return terms == {0} or {-1, 1} <= terms

    def visit(i):
        if i == len(todo):
            yield chi.copy()
            return
        t = todo[i]
        for d in (-1, 1, 0):
            chi[t] = d
            if all(consistent(row) for row in rules[t]):
                yield from visit(i+1)
        del chi[t]

    yield from visit(0)


def checks(k):
    table, surf, fixed = known(k)
    rows = [row for row in catalog() if len(row[0]) == k]
    keys = sorted(set(b for b, _, _ in rows))
    iso = project(keys[0])
    orbits = Counter(
        min(renamed(b, p) for p in iso)
        for b in product(range(4), repeat=k) if all(b[i] != i for i in range(k))
    )
    assert sorted(orbits) == keys and sum(orbits.values()) == 3**k
    assert len(rows) == (8 if k == 3 else 13)
    for b, req, path in rows:
        marks = pattern(b)
        assert sorted(i for i in path if len(i) == 1) == list("ABCD"[:k])
        assert len(set(path)) == len(path)
        cells = [digits(t) for t in path if len(t) == 4]
        assert all(t in table for t in cells)
        assert set(req) == set(cells) - fixed.keys()
        assert outer(cells, fixed | req) == surf
        for i, v in enumerate(path):
            w = path[(i+1) % len(path)]
            if len(v) == len(w) == 4:
                assert len(set(v) & set(w)) == 3
            if len(v) == 1:
                left, right = digits(path[i-1]), digits(w)
                m, n = marks[ord(v)-65]
                assert ((set(m) <= set(left) and set(n) <= set(right)) or
                        (set(n) <= set(left) and set(m) <= set(right)))

    def exceptional(chi):
        return (all(chi[digits(w)] == 0 for w in ["0246", "1357", "2567", "3467"])
                and chi[digits("1456")] <= 0 <= chi[digits("0457")])

    def swap(req):
        # (01)(23) and the corresponding permutation of the tips
        return {indices(t): s*parity(t)
                for r, s in req.items() for t in [tuple(i ^ 1 for i in r)]}

    hard = digits("1001")
    requests = {b: [req for v, req, _ in rows if b == v] for b in keys}
    if k == 4:
        requests[hard] += [swap(r) for r in requests[hard]]

    total = blocked = 0
    for chi in circuit_states(k):
        total += 1
        for b in keys:
            hit = any(all(chi[t] == d for t, d in req.items()) for req in requests[b])
            if b == hard and exceptional(chi):
                assert not hit and all(not s or table[t] == s for t, s in chi.items())
                blocked += 1
            else:
                assert hit, (k, b, chi)
    print(k, "neighbors", sum(orbits.values()), "markings in", len(keys), "orbits,",
          len(rows), "rows,", total, "sign assignments,", blocked, "exceptional")
    if k == 4:
        assert (total, blocked) == (7135, 4)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with Python assertions enabled")
    checks(3)
    checks(4)
