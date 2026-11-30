"""Find a sufficient set of commutator identity tests in the marked group."""

import argparse
from collections import defaultdict, deque
from hashlib import sha256
from itertools import permutations

from hall_witt import prepare


def symmetry_links(splits):
    """A common bracket expression up to a marking permutation gives equivalent zero tests."""
    lengths = [1] * len(splits)
    best = [None] * len(splits)
    # Use one certified expression per node. Each postfix symbol uses three bits.
    for i, choices in enumerate(splits[5:], 5):
        x, y = choices[0]
        lengths[i] = lengths[x] + lengths[y] + 1
    for perm in permutations((1, 2, 3, 4)):
        codes = [0, *perm]
        for i, choices in enumerate(splits[5:], 5):
            left, right = choices[0]
            if codes[left] > codes[right]:
                left, right = right, left
            value = (codes[left] << (3 * (lengths[right] + 1))) | (codes[right] << 3)
            codes.append(value)
            if best[i] is None or value < best[i]:
                best[i] = value

    first = {}
    for i in range(5, len(splits)):
        other = first.setdefault(best[i], i)
        if other != i:
            yield (frozenset((i,)), other)
            yield (frozenset((other,)), i)


class Consequences:
    def __init__(self, implications):
        self.waiting = defaultdict(list)
        for premises, conclusion in implications:
            if conclusion in premises:
                continue
            for premise in premises:
                self.waiting[premise].append((premises, conclusion))

    def extend(self, known, seeds):
        queue = deque()
        for seed in seeds:
            if seed not in known:
                known.add(seed)
                queue.append(seed)
        while queue:
            node = queue.popleft()
            for required, conclusion in self.waiting[node]:
                if conclusion not in known and required <= known:
                    known.add(conclusion)
                    queue.append(conclusion)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--depth", type=int, choices=(1, 2, 3, 10), default=1)
    parser.add_argument(
        "--list", action="store_true", help="print the sufficient tests"
    )
    parser.add_argument("--weight", type=int, choices=(11,14), default=11)
    parser.add_argument("--pair-guards", action="store_true", help="use the commuting-subgroup consequences of the all-involutions law")
    args = parser.parse_args()
    terms, values, survivors, rules, seeds = prepare(args.depth, weight=args.weight, admissible_guards=args.pair_guards)
    print("Word weight and input count:", args.weight, len(values))
    print("Survivors after tree tests:", len(survivors))
    rules.update(symmetry_links(terms.splits))
    implications = Consequences(rules)
    proven = set()
    implications.extend(proven, seeds)
    undecided = [w for w in survivors if values[w] not in proven]
    print("Unconditional additional vanishing:", len(survivors) - len(undecided))
    orders = (undecided, reversed(undecided))
    best = None
    for order in orders:
        known = set(proven)
        tests = []
        for word in order:
            if values[word] not in known:
                tests.append(word)
                implications.extend(known, [values[word]])
        if best is None or len(tests) < len(best):
            best = sorted(tests)
    # Start afresh with only the selected word hypotheses and unconditional seeds.
    checked = set()
    implications.extend(checked, [*seeds, *(values[w] for w in best)])
    assert all(values[w] in checked for w in survivors)
    print("Sufficient tests:", len(best))
    print(
        "Test-list SHA-256:",
        sha256("".join(w + "\n" for w in best).encode("ascii")).hexdigest(),
    )
    if args.list:
        print(*best, sep="\n")


if __name__ == "__main__":
    main()
