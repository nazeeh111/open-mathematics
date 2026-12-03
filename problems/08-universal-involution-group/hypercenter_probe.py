"""Saturate bounded ordinary commutator trees modulo the hypercenter."""

from argparse import ArgumentParser
from collections import Counter, defaultdict, deque
from functools import cache
from itertools import combinations, permutations, product
from pathlib import Path
import json
import re

from fixed_word_lifts import mark_canonical, words
from hall_witt import build_rotations, close
from local_tree_probe import LocalThree, local_code
from test_basis import Consequences
from tree_reduction import Terms



def tree_covers(terms, max_atoms, max_leaves):
    @cache
    def covers(node):
        result = {(frozenset((node,)), (node,), 1)}
        for a, b in terms.splits[node]:
            for atoms_a, code_a, size_a in covers(a):
                for atoms_b, code_b, size_b in covers(b):
                    atoms = atoms_a | atoms_b
                    size = size_a + size_b
                    if len(atoms) <= max_atoms and size <= max_leaves:
                        left, right = sorted((code_a, code_b))
                        result.add((atoms, left + right + (0,), size))
        return result

    return covers


def rank_three_rules(terms, nodes, collect_blocks=False):
    """Use only rank-three identities and normal closures of pair commutators."""
    local = LocalThree()
    multiply = local.model.multiply

    @cache
    def kernel(relators):
        seeds = sorted(relators)
        for x in seeds:
            for mark in (1, 2, 3):
                y = multiply(multiply(mark, x), mark)
                if y not in seeds:
                    seeds.append(y)
        normal = [0]
        seen = {0}
        for x in normal:
            for y in seeds:
                z = multiply(x, y)
                if z not in seen:
                    seen.add(z)
                    normal.append(z)
        return seen

    covers = tree_covers(terms, 3, 4)

    edges = tuple(combinations((1, 2, 3), 2))
    masks = [m for size in range(4) for m in combinations(edges, size)]
    added = set()
    blocks = defaultdict(set)
    pair_values = {edge: local.evaluate("".join(map(str, edge)) + "0") for edge in edges}
    for node in nodes:
        for atoms, expr, _ in covers(node):
            if len(atoms) != 3:
                continue
            assignment = tuple(sorted(atoms))
            image = local.evaluate(local_code(expr, assignment))
            if collect_blocks:
                blocks[assignment].add((image, node))
            sufficient = []
            for mask in masks:
                if any(old <= frozenset(mask) for old in sufficient):
                    continue
                if image in kernel(frozenset(pair_values[edge] for edge in mask)):
                    sufficient.append(frozenset(mask))
                    premises = frozenset(terms.bracket(assignment[i - 1], assignment[j - 1])
                                         for i, j in mask)
                    added.add((premises or frozenset((0,)), node))
    if collect_blocks:
        for assignment, entries in blocks.items():
            for (i, j), image in pair_values.items():
                entries.add((image, terms.bracket(assignment[i - 1], assignment[j - 1])))
    return added, tuple(tuple(entries) for entries in blocks.values()), kernel

def check_b2_upper_central():
    """Check B2 in the ordinary group, independently of hypercentral seeds."""
    terms = Terms(class_six_guard=True)

    @cache
    def value(word):
        return word[0] if len(word) == 1 else terms.bracket(value(word[:-1]), word[-1])

    base = (1, 2, 3, 1, 4, 3, 1)
    assert all(value(base + tail) == 0 for tail in product(range(1, 5), repeat=4))


def center_certificate(terms, targets, seed_sources, rule_sources, output=None, replay=None):
    """Export a backward slice; replay checks membership and earlier premises."""
    @cache
    def expression(node):
        if node <= 4:
            return "e" if not node else str(node - 1)
        x, y = terms.splits[node][0]
        return "(" + expression(x) + expression(y) + ")"

    def check(rows):
        known = set()
        for node, word, tag, left in rows:
            prerequisites = frozenset(left)
            assert node not in known and word == expression(node)
            assert prerequisites <= known
            if prerequisites:
                assert rule_sources[prerequisites, node] == tag
            else:
                assert seed_sources[node] == tag
            known.add(node)
        assert set(targets) <= known
        print("Checked unconditional backward proof rows:", len(rows), flush=True)

    if replay is not None:
        check(json.loads(replay.read_text()))
        return

    waiting = defaultdict(list)
    for left, node in sorted(rule_sources, key=lambda r: (len(r[0]), r[1], tuple(sorted(r[0])))):
        for premise in left:
            waiting[premise].append((left, node))
    proof = {node: (tag, ()) for node, tag in seed_sources.items()}
    agenda = deque(sorted(proof))
    while agenda and not all(t in proof for t in targets):
        premise = agenda.popleft()
        for left, node in waiting[premise]:
            if node not in proof and all(x in proof for x in left):
                proof[node] = (rule_sources[left, node], tuple(sorted(left)))
                agenda.append(node)

    rows = []
    @cache
    def visit(node):
        tag, left = proof[node]
        for premise in left:
            visit(premise)
        rows.append([node, expression(node), tag, list(left)])

    for target in targets:
        visit(target)
    check(rows)
    output.write_text(json.dumps(rows, separators=(",", ":")) + "\n")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("lifts", type=Path)
    parser.add_argument("--weight", type=int, default=10)
    parser.add_argument("--depth", type=int, default=1)
    parser.add_argument("--rank-three", action="store_true")
    parser.add_argument("--all-local-zeros", action="store_true")
    parser.add_argument("--tests", type=Path)
    parser.add_argument("--rotated-centers", action="store_true")
    parser.add_argument("--equations", type=Path)
    parser.add_argument("--proved-equations", type=Path)
    parser.add_argument("--rank-three-center-lift", action="store_true",
                        help="verify the rank-three center lift from ordinary rules alone")
    certificate = parser.add_mutually_exclusive_group()
    certificate.add_argument("--export-center-certificate", type=Path)
    certificate.add_argument("--replay-center-certificate", type=Path)
    parser.add_argument("--check-subset", type=Path, help="only assume these candidate equations on the constructed graph")
    parser.add_argument("--class-two-template", action="store_true")
    parser.add_argument("--module-zeros", action="store_true",
                        help="use both ordinary zero tails proved in first-obstruction-module.md")
    parser.add_argument("--class-two-table", type=Path)
    parser.add_argument("--coordinates", type=Path)
    args = parser.parse_args()
    if args.rank_three_center_lift and (not args.class_two_template or args.equations
                                        or args.class_two_table or args.module_zeros):
        parser.error("--rank-three-center-lift requires --class-two-template and ordinary inputs only")
    certificate_enabled = args.export_center_certificate or args.replay_center_certificate
    if certificate_enabled and not args.rank_three_center_lift:
        parser.error("Center certificates require --rank-three-center-lift")
    if args.rank_three_center_lift:
        check_b2_upper_central()
        print("Verified all 256 ordinary fourth tails of B2.", flush=True)
    terms = Terms(admissible_guards=True)
    relabelings = tuple(permutations(range(1, 5)))

    @cache
    def value(word):
        return word[0] if len(word) == 1 else terms.bracket(value(word[:-1]), word[-1])

    targets = sorted(words(args.weight), key=lambda word: (len(word), word))
    nodes = {word: value(word) for word in targets}
    seed_words = [tuple(map(int, re.findall("[1-4]", word)))
                  for word in re.findall(r"\[([1-4, ]+)\]", args.lifts.read_text())
                  if "," in word]
    lift_seeds = {*(value(tuple(perm[i - 1] for i in word))
                  for perm in relabelings for word in seed_words)}
    rules = set()
    tested_words = []
    if args.tests:
        tested_words = re.findall(r"(?m)^[0-3]{11}$", args.tests.read_text())
    tested_values = {word: value(tuple(int(mark) + 1 for mark in word)) for word in tested_words}
    roots = set(nodes.values()) | set(tested_values.values())
    equations = []
    equation_rules = []
    proved_seeds = set()
    proved_lines = set(args.proved_equations.read_text().splitlines()) if args.proved_equations else set()
    if args.equations:
        if not args.coordinates:
            parser.error("--equations requires --coordinates")
        coordinates = {}
        for line in args.coordinates.read_text().splitlines():
            if line.startswith(("TERM ", "BASIS ")):
                _, label, number = line.split()
                coordinates[label] = int(number)
        input_lines = args.equations.read_text().splitlines()
        for line in dict.fromkeys([*input_lines, *sorted(proved_lines)]):
            if " = " not in line:
                continue
            lhs, rhs = line.split(" = ")
            factors = [lhs, *(rhs.split() if rhs != "1" else [])]
            remainder = 0
            for label in factors:
                remainder ^= coordinates[label]
            if remainder:
                raise ValueError(f"Not an equality in M: {line}")
            orbit_factors = []
            for label in factors:
                if label.startswith("B"):
                    continue
                word = tuple(int(x) + 1 for x in label)
                orbit_factors.append(value(word))
                for perm in relabelings:
                    renamed = tuple(perm[x - 1] for x in word)
                    normalized = mark_canonical(renamed)
                    reverse = mark_canonical((renamed[1], renamed[0]) + renamed[2:])
                    sibling = value(min(normalized, reverse))
                    origin = value(word)
                    roots.update((origin, sibling))
                    rules.add((frozenset((origin,)), sibling))
                    rules.add((frozenset((sibling,)), origin))
            if line in proved_lines:
                if len(orbit_factors) != 1:
                    raise ValueError("A proved seed must have just one simple factor")
                proved_seeds.add(orbit_factors[0])
            else:
                equations.append(line)
                equation_rules.append(orbit_factors)
        print("Verified finite-image equations:", len(equations) + len(proved_seeds),
              "; unconditional equations:", len(proved_seeds), flush=True)

    centers = set()
    for word, node in nodes.items():
        if not node:
            continue
        if len(word) < args.weight:
            tail = frozenset(terms.bracket(node, mark) for mark in range(1, 5))
            centers.add((tail, node))
            roots.update(tail)
        for perm in relabelings:
            renamed = mark_canonical(tuple(perm[i - 1] for i in word))
            reversed_first = mark_canonical((renamed[1], renamed[0]) + renamed[2:])
            sibling = nodes.get(min(renamed, reversed_first))
            if sibling is not None and sibling != node:
                rules.add((frozenset((node,)), sibling))
                rules.add((frozenset((sibling,)), node))
    explored, cycles = build_rotations(terms, sorted(roots), args.depth)
    print("Tree roots:", len(roots), "rotation nodes:", len(explored), "cycles:", len(cycles),
          flush=True)
    if args.rotated_centers:
        @cache
        def degree(node):
            return min((degree(a) + degree(b) for a, b in terms.splits[node]), default=1)

        tail_roots = set()
        for node in explored:
            if not node or degree(node) >= args.weight:
                continue
            tail = frozenset(terms.bracket(node, mark) for mark in range(1, 5))
            centers.add((tail, node))
            tail_roots.update(tail)
        print("Rotated center checks:", len(centers), "tails:", len(tail_roots), flush=True)
        explored = set(explored) | tail_roots

    seeds = {0}
    seed_sources = {0: "identity"}
    if args.rank_three_center_lift:
        # The class-two local result proves 01230320=1 and 0123020=B2.
        # B2 is a previously certified upper-central word.
        for word in ("01230320", "0123020"):
            for perm in relabelings:
                node = value(tuple(perm[int(i)] for i in word))
                seeds.add(node)
                seed_sources.setdefault(node, "class-two-zero" if word == "01230320" else "B2")
    if args.module_zeros:
        # q=[a,b,c,d,a,d,c]. Both tails vanish in the ordinary group.
        for word in ("0123032102", "01230321201"):
            for permutation in relabelings:
                seeds.add(value(tuple(permutation[int(digit)] for digit in word)))

    if args.class_two_table and not args.class_two_template:
        parser.error("--class-two-table requires --class-two-template")
    symmetry_rules = set(rules) if certificate_enabled else set()
    equal_template = set()
    if args.class_two_template:
        @cache
        def chains(node, length):
            if length == 1:
                return {(node,)}
            return {chain + (b,) for a, b in terms.oriented(terms.splits[node])
                    for chain in chains(a, length - 1)}

        @cache
        def applies(y, a, c):
            return (terms.commutes(y, c)
                    and terms.commutes(terms.bracket(y, a), c)
                    and terms.commutes(terms.bracket(a, c), y))

        zero_template = set()
        equal_template = set()
        for node in explored:
            for y, d, a, d2, c, a2 in chains(node, 6):
                if d == d2 and a == a2 and applies(y, a, c):
                    zero_template.add(node)
                    break
            for y, d, a, c, d2, a2 in chains(node, 6):
                if d == d2 and a == a2 and applies(y, a, c):
                    zero_template.add(node)
                    break
            for y, d, a, c, a2 in chains(node, 5):
                if a != a2 or not applies(y, a, c):
                    continue
                rotated = value((y, a, d, c, a))
                if node != rotated:
                    equal_template.add(tuple(sorted((node, rotated))))
        if args.class_two_table:
            _, found, contents = args.class_two_table.read_text().partition("BEGIN_LOCAL_class_two\n")
            rows, ended, _ = contents.partition("END_LOCAL_class_two")
            if not found or not ended:
                raise ValueError("Missing class-two local table boundaries")
            table = {code: int(local_id) for code, local_id in map(str.split, rows.splitlines())}
            if len(table) != 9535:
                raise ValueError("Incomplete class-two local table")
            covers = tree_covers(terms, 4, 6)
            local_values = {}
            comparisons = 0
            for node in explored:
                for atoms, expression, _ in covers(node):
                    if len(atoms) != 4:
                        continue
                    for y, c, a, d in permutations(sorted(atoms)):
                        if not applies(y, a, c):
                            continue
                        assignment = (y, c, a, d)
                        local_id = table[local_code(expression, assignment)]
                        comparisons += 1
                        if local_id == 1:
                            zero_template.add(node)
                        else:
                            other = local_values.setdefault((assignment, local_id), node)
                            if node != other:
                                equal_template.add(tuple(sorted((node, other))))
            print("Class-two exact local comparisons:", comparisons, flush=True)
        seeds.update(zero_template)
        for node in zero_template:
            seed_sources.setdefault(node, "class-two-zero")
        for a, b in equal_template:
            rules.add((frozenset((a,)), b))
            rules.add((frozenset((b,)), a))
        print("Class-two template zeros:", len(zero_template),
              "equality links:", len(equal_template), flush=True)

    for node in explored:
        if any(terms.commutes(a, b) for a, b in terms.splits[node]):
            seeds.add(node)
            seed_sources.setdefault(node, "ordinary-zero")
    blocks = ()
    local_rules = ()
    if args.rank_three or args.all_local_zeros:
        local_rules, blocks, kernel = rank_three_rules(terms, explored, args.all_local_zeros)
        print("Rank-three conditional implications:", len(local_rules), flush=True)
        rules.update(local_rules)
        if blocks:
            print("Dynamic exact rank-three blocks:", len(blocks), flush=True)
    child_rules = set()
    hall_rules = set()
    for idx, splits in enumerate(terms.splits):
        for a, b in splits:
            child_rules.add((frozenset((a,)), idx))
            child_rules.add((frozenset((b,)), idx))
    for cycle in cycles:
        for i, j in combinations(range(3), 2):
            hall_rules.add((frozenset((cycle[i], cycle[j])), cycle[3 - i - j]))
    rules.update(child_rules | hall_rules)

    def local_extend(known, propagate):
        while blocks:
            extra = set()
            for block in blocks:
                relators = frozenset(image for image, node in block if image and node in known)
                if not relators:
                    continue
                normal = kernel(relators)
                extra.update(node for image, node in block if node not in known and image in normal)
            if not extra:
                break
            propagate.extend(known, extra)

    seeds.update(proved_seeds)
    if certificate_enabled:
        targets = (value((1, 2, 4, 1)), value((1, 2, 3, 1, 4)))
        template_rules = {(frozenset((x,)), y) for a, b in equal_template
                          for x, y in ((a, b), (b, a))}
        types = (("symmetry", symmetry_rules), ("rank-three", local_rules),
                 ("class-two-equality", template_rules), ("child", child_rules),
                 ("Hall-Witt", hall_rules), ("center", centers))
        rule_sources = {rule: kind for kind, source in types for rule in source}
        assert set(rule_sources) == rules | centers
        assert set(seed_sources) == seeds
        center_certificate(terms, targets, seed_sources, rule_sources,
                           args.export_center_certificate, args.replay_center_certificate)
        return

    baseline = close(rules | centers, seeds)
    if args.rank_three_center_lift:
        # The first word is U with c and d interchanged. The second
        # is [U,d]; U already centralizes the other three marks in G3.
        assert value((1, 2, 4, 1)) in baseline
        assert value((1, 2, 3, 1, 4)) in baseline
        print("Certified U and [U,d] hypercentral before dynamic local closure.", flush=True)
        return
    propagator = Consequences(rules | centers)
    before = close(rules, seeds | lift_seeds)
    after = close(rules | centers, seeds | lift_seeds)
    local_extend(baseline, propagator)
    if blocks:
        local_extend(before, Consequences(rules))
    local_extend(after, propagator)
    for label, tested in (("No lift seeds", baseline), ("No center rule", before),
                          ("Centerless closure", after)):
        print(label, ": zeros", len(tested), "canonical words by weight:",
              sorted(Counter(len(w) for w, node in nodes.items() if node and node in tested).items()))
        if tested_values:
            print("  Residual test words covered:", sum(x in tested for x in tested_values.values()),
                  "of", len(tested_values))
    if tested_values:
        print("Covered residual strings:", [word for word, node in tested_values.items() if node in after])
    if args.class_two_template:
        print("Short canonical words covered:",
              ["".join(str(i - 1) for i in w) for w, node in nodes.items()
               if 0 < node and len(w) <= 6 and node in after])
    s = (1, 2, 3, 4, 1)
    print("Prefixes of s in hypercenter:",
          [i for i in range(1, len(s) + 1) if value(s[:i]) in after])
    print("Mark brackets of s in hypercenter:",
          [mark for mark in range(1, 5) if terms.bracket(value(s), mark) in after])

    if equations:

        def replay(indices):
            known = set(after)
            while True:
                previous = len(known)
                for i in indices:
                    pending = [node for node in equation_rules[i] if node not in known]
                    if len(pending) == 1:
                        propagator.extend(known, pending)
                if len(known) != previous:
                    local_extend(known, propagator)
                if len(known) == previous:
                    return known

        retained = list(range(len(equations)))
        if args.check_subset:
            requested = [line for line in args.check_subset.read_text().splitlines() if " = " in line]
            if not requested or not set(requested) <= set(equations):
                raise ValueError("Subset must name candidate equations from the input")
            selected = [equations.index(line) for line in requested]
            if value(s) not in replay(selected):
                raise ValueError("Selected equations failed to close s")
            print("Verified conditional closure of s from", len(selected), "selected equations.")
            return
        full = replay(retained)
        print("Prefixes of s with all equations:",
              [i for i in range(1, len(s)+1) if value(s[:i]) in full])
        if value(s) not in full:
            print("Full equation list did not close s in this bounded graph.")
            return
        individually_redundant = [i+1 for i in retained
                                  if value(s) in replay([j for j in retained if j != i])]
        print("Individually removable equations:", individually_redundant)
        # Monotonicity lets us stop descending when a subset fails.
        smallest = tuple(retained)
        visited = set()
        def descend(indices):
            nonlocal smallest
            if indices in visited:
                return
            visited.add(indices)
            if value(s) not in replay(indices):
                return
            if (len(indices), indices) < (len(smallest), smallest):
                smallest = indices
            for i in range(len(indices)):
                descend(indices[:i] + indices[i+1:])

        descend(tuple(retained))
        retained = smallest
        print("Tested monotone subsets:", len(visited))
        print("Retained finite-image equalities:", len(retained))
        for i in retained:
            print(equations[i])



if __name__ == "__main__":
    main()
