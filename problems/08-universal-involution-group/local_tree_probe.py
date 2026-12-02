"""Use exact small groups to test local covers of residual commutator trees."""

import argparse
from collections import Counter
from functools import cache
from hashlib import sha256
from itertools import combinations, permutations
from pathlib import Path
import re

from first_residual_module import Group
from hall_witt import build_rotations, close
from tree_reduction import Terms
from test_basis import Consequences, symmetry_links


def tables(path):
    values = {}
    name = None
    for line in path.read_text().splitlines():
        if line.startswith("BEGIN_LOCAL_"):
            name = line.removeprefix("BEGIN_LOCAL_")
            values[name] = {}
        elif line.startswith("END_LOCAL_"):
            name = None
        elif name is not None:
            code, pos = line.split()
            values[name][code] = int(pos)
    assert set(values) == {"adjacent", "disjoint"}
    assert len(values["adjacent"]) == len(values["disjoint"]) == 1525
    return values


def local_code(code, assignment):
    coordinates = {node: str(i) for i, node in enumerate(assignment, 1)}
    stack = []
    for token in code:
        if token:
            stack.append(coordinates[token])
        else:
            b, a = stack.pop(), stack.pop()
            stack.append("".join(sorted((a, b))) + "0")
    return stack[0]


class LocalThree:
    def __init__(self):
        self.model = Group()

    @cache
    def evaluate(self, code):
        stack = []
        for symbol in code:
            if symbol != "0":
                stack.append(int(symbol))
            else:
                b, a = stack.pop(), stack.pop()
                product = self.model.multiply(a, b)
                stack.append(self.model.multiply(product, product))
        return stack[0]

    @cache
    def projection(self, edges):
        multiply = self.model.multiply
        generators = [1, 2, 3]
        relators = []
        for a, b in edges:
            ab = multiply(a, b)
            relators.append(multiply(ab, ab))
            x = 6 - a - b
            rotation = multiply(x, ab)
            square = multiply(rotation, rotation)
            relators.append(multiply(square, square))
        # Add conjugates, then close under multiplication. Every appended
        # relator vanishes when the corresponding two marks commute.
        seeds = list(set(relators))
        for r in seeds:
            for s in generators:
                new = multiply(multiply(s, r), s)
                if new not in seeds:
                    seeds.append(new)
        normal = [0]
        visited = {0}
        for r in normal:
            for s in seeds:
                new = multiply(r, s)
                if new not in visited:
                    visited.add(new)
                    normal.append(new)

        result = [None] * len(self.model.units)
        for element, representative in enumerate(result):
            if representative is None:
                for n in normal:
                    result[multiply(element, n)] = element
        return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("words", type=Path)
    parser.add_argument("tables", type=Path)
    parser.add_argument("--depth", type=int, default=10)
    parser.add_argument("--passes", type=int, default=6)
    parser.add_argument("--list", action="store_true")
    parser.add_argument("--class-six-guard", action="store_true")
    options = parser.parse_args()
    words = sorted(set(re.findall(r"(?m)^[0-3]{11}$", options.words.read_text())))
    assert len(words) == 311
    assert sha256("".join(w+"\n" for w in words).encode("ascii")).hexdigest() == (
        "9f7241f2d7ef9dc6f559c3952f9a31a9d013317034c2ab12c4a13729044b9c91"
    )
    four = tables(options.tables)
    three = LocalThree()
    terms = Terms(admissible_guards=True, class_six_guard=options.class_six_guard)

    @cache
    def prefix(word):
        if len(word) == 1:
            return 1 + int(word)
        return terms.bracket(prefix(word[:-1]), 1 + int(word[-1]))

    @cache
    def tree_covers(node):
        answer = {(frozenset((node,)), (node,), 1)}
        for a, b in terms.splits[node]:
            for atoms_a, code_a, leaves_a in tree_covers(a):
                for atoms_b, code_b, leaves_b in tree_covers(b):
                    leaves = leaves_a + leaves_b
                    if leaves > 5:
                        continue
                    atoms = atoms_a | atoms_b
                    if len(atoms) > 4:
                        continue
                    first, second = sorted((code_a, code_b))
                    answer.add((atoms, first + second + (0,), leaves))
        return answer

    roots = sorted({prefix(word[:length]) for word in words for length in range(2, 12)})
    nodes, cycles = build_rotations(terms, roots, options.depth)
    seeds = {0}
    for node in nodes:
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
    implications.update(symmetry_links(terms.splits))
    zero_before = close(implications, seeds)
    zero_current = zero_before

    @cache
    def edges(atoms):
        return frozenset(frozenset((a, b)) for a, b in combinations(atoms, 2)
                         if terms.bracket(a, b) in zero_current or terms.commutes(a, b))

    seen = {}
    links = set()
    added = {}
    counts = Counter()

    def compare(node, kind, assignment, code, value, zero):
        counts[kind] += 1
        if value == zero:
            if node not in zero_before:
                added.setdefault(node, (kind, assignment, code))
            return
        key = kind, assignment, value
        old = seen.setdefault(key, node)
        if old != node:
            links.add(tuple(sorted((old, node))))

    def scan():
        for node in nodes:
            if not node:
                continue
            for atoms, encoding, leaves in tree_covers(node):
                atoms = tuple(sorted(atoms))
                if len(atoms) == 3 and leaves <= 4:
                    edges3 = tuple((i + 1, j + 1) for i, j in combinations(range(3), 2)
                                   if frozenset((atoms[i], atoms[j])) in edges(atoms))
                    code = local_code(encoding, atoms)
                    image = three.projection(edges3)[three.evaluate(code)]
                    compare(node, ("rank3", edges3), atoms, code, image, 0)
                if len(atoms) != 4 or len(edges(atoms)) < 2:
                    continue
                graph = edges(atoms)
                for assignment in permutations(atoms):
                    a, b, c, d = assignment
                    if frozenset((a, b)) not in graph:
                        continue
                    code = local_code(encoding, assignment)
                    if frozenset((a, c)) in graph:
                        compare(node, "adjacent", assignment, code, four["adjacent"][code], 1)
                    if frozenset((c, d)) in graph:
                        compare(node, "disjoint", assignment, code, four["disjoint"][code], 1)

    for round_no in range(options.passes):
        edges.cache_clear()
        scan()
        for a, b in links:
            implications.add((frozenset((a,)), b))
            implications.add((frozenset((b,)), a))
        after = close(implications, seeds | added.keys())
        print("Local pass", round_no + 1, ": zero nodes", len(after),
              "local equality links", len(links), flush=True)
        if after == zero_current:
            print("Local commutation closure stabilized.", flush=True)
            break
        zero_current = after

    propagate = Consequences(implications)
    proven = set()
    propagate.extend(proven, seeds | added.keys())
    eliminated = [word for word in words if prefix(word) in proven]
    remaining = [word for word in words if prefix(word) not in proven]
    candidates = []
    for order in (remaining, list(reversed(remaining))):
        known = set(proven)
        tests = []
        for word in order:
            if prefix(word) not in known:
                tests.append(word)
                propagate.extend(known, [prefix(word)])
        assert all(prefix(word) in known for word in words)
        candidates.append(tests)
    best = min(candidates, key=len)
    # Remove hypotheses that another tested word now implies. Check
    # the entire original list after each removal so the implication
    # never uses an already discarded hypothesis.
    for word in best[:]:
        necessary = [w for w in best if w != word]
        known = set(proven)
        propagate.extend(known, (prefix(w) for w in necessary))
        if all(prefix(w) in known for w in words):
            best = necessary
    best.sort()
    known = set()
    propagate.extend(known, [*seeds, *added.keys(), *(prefix(w) for w in best)])
    assert all(prefix(word) in known for word in words)
    print("Tested local covers:", sorted(counts.items(), key=lambda item: str(item[0])))
    print("New local zeros:", len(added), "local equality links:", len(links))
    print("Original words proved zero:", len(eliminated))
    print("Remaining sufficient tests:", len(best))
    print("Remaining list SHA-256:",
          sha256("".join(w+"\n" for w in best).encode("ascii")).hexdigest())
    if options.list:
        print(*best, sep="\n")


if __name__ == "__main__":
    main()
