"""Clausal tests for a choice of one among several sorting domains."""
from itertools import product

from controls import run
from projections import matchings, require
from slices import connected
from suffix import Formula, chain, outputs, relabel, window


def build(n, depth, domains):
    """Require at least one entire domain. Share each test and its word variables."""
    require(len(domains) >= 2 and all(connected(X, n) for X in domains),
            "missing choice or disconnected test")
    order = chain(set.intersection(*map(set, domains)), n)
    tests = [relabel(X, order) for X in domains]
    f = Formula(n, depth)
    selectors = [f.var() for _ in tests]
    f.add(*selectors)
    guards = {}
    union = set.union(*tests)
    for x in sorted(union, key=lambda y: (window(y, n)[1] - window(y, n)[0], y)):
        uses = tuple(i for i, Y in enumerate(tests) if x in Y)
        if len(uses) == len(tests):
            f.add_word(x)
            continue
        if uses not in guards:
            if len(uses) == 1:
                guards[uses] = selectors[uses[0]]
            else:
                guards[uses] = f.var()
                for i in uses:
                    f.add(-selectors[i], guards[uses])
        first = len(f.clauses)
        f.add_word(x)
        for j in range(first, len(f.clauses)):
            f.clauses[j] = (-guards[uses],) + f.clauses[j]
    return f, order, len(union), selectors


def instance(n, domains):
    return build(n, 6, domains)[:3]


def feasible(clauses, fixed):
    """Tiny independent truth search used only at width four."""
    while True:
        pending = []
        forced = set()
        for row in clauses:
            if any(x in fixed for x in row):
                continue
            rest = tuple(x for x in row if -x not in fixed)
            if not rest:
                return False
            if len(rest) == 1:
                if -rest[0] in forced:
                    return False
                forced.add(rest[0])
            else:
                pending.append(rest)
        if not pending:
            return True
        if not forced:
            g = pending[0][0]
            return feasible(pending, fixed | {g}) or feasible(pending, fixed | {-g})
        fixed = fixed | forced
        clauses = pending


def allowed(rows):
    if any(set(a) & set(b) for a, b in zip(rows, rows[1:])):
        return False
    last = rows[-1]
    if any(j-i != 1 for i, j in last):
        return False
    used = {k for pair in last for k in pair}
    if any(i not in used and i+1 not in used for i in range(3)):
        return False
    for i, j in rows[-2]:
        ends = ((i, i+1) in last) + ((j-1, j) in last)
        if j-i >= 2 and ends < j-i-1:
            return False
    return True


def controls():
    layers = tuple(matchings(range(4)))
    domains = [outputs(4, (row,)) for row in
               ((), ((0, 1),), ((0, 1), (2, 3)), ((0, 2),))]
    for depth in (2, 3):
        f, order, _, selectors = build(4, depth, domains)
        tests = [relabel(X, order) for X in domains]
        counts = [0] * len(tests)
        for rows in product(layers, repeat=depth):
            if not allowed(rows):
                continue
            fixed = {var if (i, j) in rows[t] else -var
                     for (t, i, j), var in f.gates.items()}
            require(not feasible(f.clauses, fixed | {-s for s in selectors}),
                    "missing selector disjunction")
            for i, X in enumerate(tests):
                state = X
                for row in rows:
                    state = {run(row, x) for x in state}
                sorted_all = state == {0, 8, 12, 14, 15}
                units = {s if i == j else -s for j, s in enumerate(selectors)}
                require(feasible(f.clauses, fixed | units) == sorted_all,
                        "guarded clauses disagree with direct sorting")
                counts[i] += sorted_all
        require(counts[0] == 0 if depth == 2 else counts[0] > 0, "four-wire depth")
        require(max(counts) > counts[0], "missing nontrivial choice")
        print("Four-wire choices at depth", depth, counts, flush=True)


if __name__ == "__main__":
    controls()
