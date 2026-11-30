"""Export verified commutator-tree identities for a finite-cover comparison."""

import argparse
from functools import cache
from itertools import combinations
import sys

from hall_witt import build_rotations, close
from tree_reduction import Terms


def canonical_words(prefix, weight=9):
    if len(prefix) == weight:
        yield prefix
        return
    for value in range(1, min(4, max(prefix) + 1) + 1):
        if value != prefix[-1]:
            yield from canonical_words(prefix + (value,), weight)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--guards", action="store_true")
    parser.add_argument("--depth", type=int, choices=(0, 1, 2), default=1)
    options = parser.parse_args()
    terms = Terms(admissible_guards=options.guards)
    words = list(canonical_words((1, 2)))

    @cache
    def value(word):
        if len(word) == 1:
            return word[0]
        return terms.bracket(value(word[:-1]), word[-1])

    @cache
    def vanishes(word):
        if len(word) == 1:
            return False
        return vanishes(word[:-1]) or terms.commutes(value(word[:-1]), word[-1])

    roots = sorted({value(word[:i]) for word in words for i in range(2, 10)})
    seeds = {0}
    for word in words:
        if vanishes(word):
            seeds.add(value(word))
    expanded, cycles = build_rotations(terms, roots, options.depth)
    for node in expanded:
        if any(terms.commutes(a, b) for a, b in terms.splits[node]):
            seeds.add(node)

    implications = set()
    for node, splits in enumerate(terms.splits):
        for a, b in splits:
            implications.add((frozenset((a,)), node))
            implications.add((frozenset((b,)), node))
    for cycle in cycles:
        for i, j in combinations(range(3), 2):
            implications.add((frozenset((cycle[i], cycle[j])), cycle[3 - i - j]))
    zero = close(implications, seeds)

    definitions = [list(splits[0]) for splits in terms.splits[5:]]
    weights = [0, 1, 1, 1, 1]
    for a, b in definitions:
        weights.append(weights[a] + weights[b])

    equalities = sorted([a, b, node] for (a, b), node in terms.known.items()
                        if weights[a] + weights[b] <= 9 and weights[node] <= 9)
    zero_nodes = sorted(node for node in zero if node and weights[node] <= 9)
    zero_words = [list(word) for word in words if value(word) in zero]
    print(f"{len(words)} canonical words, {len(zero_words)} proven zero; "
          f"{len(equalities)} tree identities, {len(zero_nodes)} zero nodes", file=sys.stderr)
    print(f"G4NinthDefs := {definitions};;")
    print(f"G4NinthRelations := {equalities};;")
    print(f"G4NinthZero := {zero_nodes};;")
    print(f"G4NinthWords := {zero_words};;")


if __name__ == "__main__":
    main()
