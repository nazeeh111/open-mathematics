"""Certify simple marking words fixed by all three complementary marks."""

import argparse
from collections import Counter
from functools import cache
from hashlib import sha256
from itertools import combinations, permutations
from pathlib import Path
import sys

from hall_witt import build_rotations, close
from local_tree_probe import LocalThree, local_code, tables
from tree_reduction import Terms


def mark_canonical(word):
    seen = {}
    return tuple(4 if x == 4 else seen.setdefault(x, len(seen) + 1) for x in word)


def words(weight):
    def extend(word):
        if 4 in word and len(word) > 1:
            if word <= mark_canonical((word[1], word[0]) + word[2:]):
                yield word
        if len(word) == weight:
            return
        limit = min(3, 1 + max((x for x in word if x != 4), default=0))
        for x in (*range(1, limit + 1), 4):
            if x == word[-1]:
                continue
            if len(word) >= 4 and word[-3] == word[-1] and word[-2] == x:
                continue
            yield from extend(word + (x,))
    return list(extend((1,))) + list(extend((4,)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--weight", type=int, choices=(7, 8, 9, 10), default=9)
    parser.add_argument("--tables", type=Path)
    args = parser.parse_args()
    arcs = Terms(admissible_guards=True)

    @cache
    def value(word):
        if len(word) == 1:
            return word[0]
        return arcs.bracket(value(word[:-1]), word[-1])

    candidates = {}
    all_words = sorted(words(args.weight), key=lambda w: (len(w), w))
    for word in all_words:
        node = value(word)
        if node:
            candidates.setdefault(node, word)
    print(f"{len(all_words)} simple words, {len(candidates)} distinct nonzero nodes", file=sys.stderr)

    direct = {}
    near = {}
    counts = Counter()
    for node, word in candidates.items():
        fixed = tuple(a for a in (1, 2, 3) if arcs.commutes(node, a))
        counts[len(fixed)] += 1
        if len(fixed) == 3:
            direct[node] = word
        elif len(fixed) == 2:
            near[node] = (word, next(a for a in (1, 2, 3) if a not in fixed))
    print("Initially certified by number of commuting marks:", sorted(counts.items()), file=sys.stderr)

    extra = {}
    if args.tables and near:
        four = tables(args.tables)
        three = LocalThree()

        @cache
        def covers(node):
            results = {(frozenset((node,)), (node,), 1)}
            for left, right in arcs.splits[node]:
                for a, x, m in covers(left):
                    for b, y, n in covers(right):
                        atoms = a | b
                        if len(atoms) <= 4 and m + n <= 5:
                            u, v = sorted((x, y))
                            results.add((atoms, u + v + (0,), m + n))
            return results

        @cache
        def commute_edges(atoms):
            return frozenset(frozenset((a, b)) for a, b in combinations(atoms, 2)
                             if arcs.commutes(a, b))

        roots = {node: arcs.bracket(node, mark) for node, (_, mark) in near.items()}
        explored, cycles = build_rotations(arcs, sorted(set(roots.values())), 3)
        implications = set()
        for cycle in cycles:
            for i, j in combinations(range(3), 2):
                implications.add((frozenset((cycle[i], cycle[j])), cycle[3 - i - j]))
        seeds = {0}
        for node in explored:
            if node == 0:
                continue
            if any(arcs.commutes(a, b) for a, b in arcs.splits[node]):
                seeds.add(node)
                continue
            for atoms, expression, leaves in covers(node):
                atoms = tuple(sorted(atoms))
                if len(atoms) == 3 and leaves <= 4:
                    edges = commute_edges(atoms)
                    edges3 = tuple((i + 1, j + 1) for i, j in combinations(range(3), 2)
                                   if frozenset((atoms[i], atoms[j])) in edges)
                    code = local_code(expression, atoms)
                    if three.projection(edges3)[three.evaluate(code)] == 0:
                        seeds.add(node)
                        break
                if len(atoms) != 4:
                    continue
                edges = commute_edges(atoms)
                if len(edges) < 2:
                    continue
                for assignment in permutations(atoms):
                    a, b, c, d = assignment
                    if frozenset((a, b)) not in edges:
                        continue
                    code = local_code(expression, assignment)
                    if ((frozenset((a, c)) in edges and four["adjacent"][code] == 1)
                        or (frozenset((c, d)) in edges and four["disjoint"][code] == 1)):
                        seeds.add(node)
                        break
                if node in seeds:
                    break
        zero = close(implications, seeds)
        extra = {node: near[node][0] for node, root in roots.items() if root in zero}
    fixed = sorted({*direct.values(), *extra.values()})
    print(f"Certified fixed words: {len(direct)} direct, {len(extra)} after local/Hall-Witt tests",
          file=sys.stderr)
    print("SHA-256:", sha256("".join("".join(map(str,w))+"\n" for w in fixed).encode()).hexdigest(),
          file=sys.stderr)
    print(f"FLSimpleWords := {[list(w) for w in fixed]};;")


if __name__ == "__main__":
    main()
