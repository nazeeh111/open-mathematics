"""Evaluate the CNF simultaneously on all small matching triples."""
from itertools import product

from controls import maps
from tails import chain, check
from three import Formula


def selection(names, triple, n):
    mate = {"U": list(range(n)), "V": list(range(n)), "F": list(range(n))}
    for label, row in zip(("U", "V", "F"), triple):
        for i, j in row:
            mate[label][i] = j
            mate[label][j] = i
    return [k for k, (tag, i, j) in enumerate(names, 1) if mate[tag][i] == j]


def bit_models(n, formula, actions):
    rows = list(actions)
    final = [row for row in rows if all(j-i == 1 for i, j in row)]
    nmodels = len(rows)**2 * len(final)
    truth = [0] * (1 << n)
    values = [0] * (1+len(formula.names))
    goal = [chain(n, n-x.bit_count()) for x in range(1 << n)]
    for j, layers in enumerate(product(rows, rows, final)):
        bit = 1 << j
        for k in selection(formula.names, layers, n):
            values[k] |= bit
        first, second, third = (actions[l] for l in layers)
        for x, y in enumerate(first):
            if third[second[y]] == goal[x]:
                truth[x] |= bit
    return (1 << nmodels)-1, truth, values


def all_three(n):
    a = maps(n)
    formula = Formula(n)
    mask, truth, values = bit_models(n, formula, a)

    short = Formula(n, eliminate=True)
    final = [row for row in a if all(j-i == 1 for i, j in row)]
    outer = list(product(a, final))
    outer_mask = (1 << len(outer))-1
    short_values = [0]*(1+len(short.names))
    for pos, (u, f) in enumerate(outer):
        for k in selection(short.names, (u, (), f), n):
            short_values[k] |= 1 << pos

    def project(m):
        # Enumeration order in bit_models is U, V, F, fastest index last.
        segment = (1 << len(final))-1
        result = 0
        for i in range(len(a)):
            union = 0
            group = m >> (i*len(a)*len(final))
            for _ in a:
                union |= group & segment
                group >>= len(final)
            result |= union << (i*len(final))
        return result

    def evaluate(clauses, m=mask, values=values):
        for clause in clauses:
            accepted = 0
            for x in clause:
                accepted |= values[x] if x > 0 else ~values[-x]
            m &= accepted
        return m

    check(evaluate(formula.rules) == mask, "structural clause")
    check(evaluate(short.rules, outer_mask, short_values) == outer_mask, "reduced structure")
    todo = [frozenset(range(1 << n))]
    seen = set(todo)
    yes = pairs = 0
    while todo:
        words = todo.pop()
        actual = mask
        for w in words:
            actual &= truth[w]
        check(evaluate(formula.conditions(words)) == actual, "wrong family of triples")
        reduced = evaluate(short.conditions(words), outer_mask, short_values)
        check(reduced == project(actual), "incorrect elimination of the middle matching")
        yes += int(bool(actual))
        pairs += actual.bit_count()
        for row, values_for_row in a.items():
            if len(row) == 1:
                new = frozenset(values_for_row[x] for x in words)
                if new not in seen:
                    seen.add(new)
                    todo.append(new)
    print(f"Width {n} tested {len(seen)} images on {mask.bit_length()} triples "
          f"with {pairs} successful combinations")
    return len(seen), mask.bit_length(), yes, pairs


def accepts(n, words, triple, eliminate=False):
    formula = Formula(n, eliminate)
    selected = set(selection(formula.names, triple, n))
    extra = formula.conditions(words)
    for clause in formula.rules + extra:
        check(any((abs(x) in selected) == (x > 0) for x in clause), "expected a model")
    return len(formula.names), len(formula.rules), len(extra)


if __name__ == "__main__":
    for i in range(2, 6):
        print(all_three(i), flush=True)
