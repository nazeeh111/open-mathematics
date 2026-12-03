"""Analyze rank-six hyperplanes of all seven-qubit graph stabilizers."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from sys import argv, stdin

SITES = range(7)
EDGES = tuple(combinations(SITES, 2))


def stabilizer_weights(graph):
    adjacency = [0]*7
    for i, (u, v) in enumerate(EDGES):
        if graph >> i & 1:
            adjacency[u] |= 1 << v
            adjacency[v] |= 1 << u
    weights = []
    for x in range(128):
        z = 0
        for i in SITES:
            if x >> i & 1:
                z ^= adjacency[i]
        weights.append((x | z).bit_count())
    return weights


def subspace(low):
    for a, b in combinations(low, 2):
        ab = a ^ b
        if ab not in low:
            continue
        for c in low - {a, b, ab}:
            if all(c ^ d in low for d in (a, b, ab)):
                return a, b, c
    return None


def maximum_clique(low):
    best = ()

    def search(chosen, remaining):
        nonlocal best
        if len(chosen) > len(best):
            best = chosen
        while len(chosen) + len(remaining) > len(best):
            v = remaining.pop()
            search(chosen + (v,), {w for w in remaining if w ^ v in low})

    # Translation in the hyperplane maps any clique to one containing zero.
    search((0,), set(low))
    return best


def character(check, syndrome):
    return -1 if (check & syndrome).bit_count() % 2 else 1


def exceptional_bound(graph, normal, low):
    assert (graph, normal, len(low)) == (44336, 127, 21)
    # Functionals on the hyperplane are syndromes modulo its normal.
    pivot = normal.bit_length() - 1
    syndromes = [s for s in range(128) if not (s >> pivot & 1)]
    sums = {s: sum(character(x, s) for x in low) for s in syndromes}
    assert Counter(sums.values()) == {21: 1, 5: 21, -3: 42}
    # Dual certificate (3 + sums[s]) / 24 majorizes the indicator of zero.
    assert all(3 + value >= 24 * (s == 0) for s, value in sums.items())
    # Primal masses have denominator 48, reaching 1/8 at zero.
    masses = {s: 6 if s == 0 else int(value == -3) for s, value in sums.items()}
    assert sum(masses.values()) == 48
    assert all(sum(mass * character(x, s) for s, mass in masses.items()) == 0 for x in low)
    return Fraction(1, 8)


def rank_two(graphs):
    cases = Counter()
    for graph, _ in graphs:
        weights = stabilizer_weights(graph)
        for normal in range(1, 128):
            plane = [x for x in range(1, 128) if not (normal & x).bit_count() % 2]
            if any(weights[x] < 4 for x in plane):
                continue
            low = {x for x in plane if weights[x] == 4}
            witness = subspace(low)
            clique = maximum_clique(low)
            cases[bool(witness), len(low), len(clique)] += 1
            if witness is None:
                assert len(clique) == 4
                assert exceptional_bound(graph, normal, low) == Fraction(1, 8)
            else:
                assert len(clique) >= 8
    assert sum(cases.values()) == 162
    assert sum(n for (has_subspace, _, _), n in cases.items() if not has_subspace) == 1
    print("Rank-two supports by (has 3-space, low words, max clique):")
    print(sorted(cases.items()))
    print("Universal rank-two projector probability bound: 1/8")


def pure_optimum(graph):
    """Use HiGHS to propose an optimum, then check both certificates exactly."""
    from scipy.optimize import linprog

    weights = stabilizer_weights(graph)
    low = [x for x in range(1, 128) if weights[x] <= 4]
    rows = [[character(x, s) for s in range(128)] for x in [0] + low]
    objective = [-1] + [0]*127
    rhs = [1] + [0]*len(low)
    result = linprog(objective, A_eq=rows, b_eq=rhs, method="highs")
    assert result.success
    primal = [Fraction(float(x)).limit_denominator(10**6) for x in result.x]
    dual = [Fraction(float(x)).limit_denominator(10**6) for x in result.eqlin.marginals]
    assert all(p >= 0 for p in primal)
    assert all(sum(a*p for a,p in zip(row, primal)) == b for row,b in zip(rows, rhs))
    assert all(sum(a*y for a,y in zip(column, dual)) <= cost
               for column, cost in zip(zip(*rows), objective))
    assert -primal[0] == dual[0]
    return primal[0]


def main():
    graphs = [tuple(map(int, line.split())) for line in stdin]
    assert len(graphs) == 59 and sum(n for _, n in graphs) == 1 << 21
    rank_two(graphs)
    if "--pure" in argv:
        results = {graph: pure_optimum(graph) for graph, _ in graphs}
        print("Exact pure-stabilizer point probabilities by orbit count:")
        print([(str(p), n) for p, n in sorted(Counter(results.values()).items())])
        print("Graph masks exceeding 1/12:")
        print([(g, str(p)) for g, p in results.items() if p > Fraction(1, 12)])


if __name__ == "__main__":
    main()
