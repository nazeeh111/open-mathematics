"""Apply a bounded Hall–Witt vanishing closure to the residual words."""

import argparse
from collections import defaultdict, deque
from functools import cache
from hashlib import sha256
from itertools import combinations

from tree_reduction import Terms, candidates


def close(implications, seeds):
    waiting = defaultdict(list)
    for premises, conclusion in implications:
        for premise in premises:
            waiting[premise].append((premises, conclusion))
    known = set(seeds)
    queue = deque(known)
    while queue:
        premise = queue.popleft()
        for premises, conclusion in waiting[premise]:
            if conclusion not in known and premises <= known:
                known.add(conclusion)
                queue.append(conclusion)
    return known


def build_rotations(terms, roots, depth):
    # Every depth-zero node is recorded and can seed or receive vanishing.
    visited = dict.fromkeys(roots, 0)
    pending = deque(roots)
    cycles = set()
    while pending:
        value = pending.popleft()
        distance = visited[value]
        if value == 0 or distance == depth:
            continue
        for left, right in terms.splits[value]:
            for child, other in ((left, right), (right, left)):
                for first, second in terms.splits[child]:
                    rotated = terms.bracket(terms.bracket(second, other), first)
                    opposite = terms.bracket(terms.bracket(other, first), second)
                    cycle = tuple(sorted((value, rotated, opposite)))
                    if len(set(cycle)) > 1:
                        cycles.add(cycle)
                    for node in (rotated, opposite):
                        if node not in visited:
                            visited[node] = distance + 1
                            pending.append(node)
    return visited, cycles


def prepare(depth, *, report=False, weight=14, admissible_guards=False):
    """Build the finite implication graph before any Hall–Witt propagation."""
    terms = Terms(admissible_guards=admissible_guards)

    @cache
    def prefix_value(word):
        if len(word) == 1:
            return 1 + int(word)
        return terms.bracket(prefix_value(word[:-1]), 1 + int(word[-1]))

    @cache
    def vanishes(word):
        if len(word) < 2:
            return False
        return vanishes(word[:-1]) or terms.commutes(prefix_value(word[:-1]), 1 + int(word[-1]))

    words = sorted(w for prefix in ("01203", "0123") for w in candidates(prefix, weight))
    # Assign every prefix node before invoking commutes(), as in tree_reduction.py.
    values = {word: prefix_value(word) for word in words}
    survivors = [word for word in words if not vanishes(word)]
    if report:
        print(f"Baseline survivors: {len(survivors)}", flush=True)
    roots = sorted({prefix_value(word[:length])
                    for word in survivors for length in range(2, len(word) + 1)})
    nodes, cycles = build_rotations(terms, roots, depth)
    if report:
        print(f"Rotation nodes: {len(nodes)}. Distinct cyclic triples: {len(cycles)}", flush=True)

    seeds = {0}
    seeds.update(value for word, value in values.items() if vanishes(word))
    for node in nodes:
        if any(terms.commutes(a, b) for a, b in terms.splits[node]):
            seeds.add(node)
    if report:
        print(f"Initial zero nodes: {len(seeds)}", flush=True)

    implications = set()
    for node, splits in enumerate(terms.splits):
        for a, b in splits:
            implications.add((frozenset((a,)), node))
            implications.add((frozenset((b,)), node))
    if report:
        without_cycles = close(implications, seeds)
        before_hall_witt = sum(values[word] in without_cycles for word in survivors)
        print(f"New zeros from seeding and parent brackets alone: {before_hall_witt}", flush=True)
    for cycle in cycles:
        for first, second in combinations(range(3), 2):
            third = 3 - first - second
            implications.add((frozenset((cycle[first], cycle[second])), cycle[third]))

    return terms, values, survivors, implications, seeds


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--depth", type=int, choices=(1, 2, 3), default=1)
    options = parser.parse_args()
    _, values, survivors, implications, seeds = prepare(options.depth, report=True)
    vanished = close(implications, seeds)
    remaining = [word for word in survivors if values[word] not in vanished]
    print(f"Hall–Witt survivors: {len(remaining)}")
    print(f"Additional zero words: {len(survivors) - len(remaining)}")
    print("Remaining list SHA-256:", sha256("".join(w + "\n" for w in remaining).encode()).hexdigest())


if __name__ == "__main__":
    main()
