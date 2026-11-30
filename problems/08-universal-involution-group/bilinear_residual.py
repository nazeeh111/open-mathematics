"""Test invariant bilinear extensions on the first marked residual module."""

import argparse
from functools import cache
from itertools import product

from first_residual_module import Group, Span, bits, permute, quotient_tests


def residual_module(group, subgroups):
    relations = Span()
    for subgroup in subgroups:
        relations.add(sum(1 << x for x in subgroup))
    relations.complete(group.right_marks)
    tests = tuple(group.reflection_tests(subgroups))
    while True:
        _, extra = quotient_tests(group, relations, tests)
        if not extra:
            return relations
        for row in extra:
            relations.add(row)
        relations.complete(group.left_marks)


def augmentation_layer(group, relations, depth):
    layer = [1 << x for x in range(len(group.units)) if x not in relations.rows]
    dimensions = [len(layer)]
    for _ in range(depth):
        next_layer = Span()
        for row in layer:
            for action in group.left_marks:
                next_layer.add(relations.reduce(row ^ permute(row, action)))
        layer = list(next_layer.rows.values())
        dimensions.append(len(layer))
    return layer, dimensions


def inverses(group):
    result = []
    for word in group.words:
        element = 0
        for marker in reversed(word):
            element = group.right_marks[marker][element]
        result.append(element)
    assert all(group.multiply(i, j) == 0 for i, j in enumerate(result))
    return result


def representatives(group, subgroups):
    unseen = set(subgroups)
    while unseen:
        representative = min(unseen)
        unseen.remove(representative)
        queue = [representative]
        for subgroup in queue:
            for left, right in zip(group.left_marks, group.right_marks):
                conjugate = tuple(sorted(right[left[i]] for i in subgroup))
                if conjugate in unseen:
                    unseen.remove(conjugate)
                    queue.append(conjugate)
        yield subgroups[representative]


class Cocycle:
    def __init__(self, group, relations, constraints):
        self.free = [i for i in range(len(group.units)) if i not in relations.rows]
        self.index = {i: j for j, i in enumerate(self.free)}
        self.offset = len(group.units)
        self.dimension = len(self.free)
        words = {word: i for i, word in enumerate(group.words)}
        self.actions = [
            [relations.reduce(1 << action[i]) for i in self.free]
            for action in group.left_marks
        ]
        self.rows = [(0,) * self.dimension]
        for word in group.words[1:]:
            marker = word[-1]
            parent = words[word[:-1]]
            self.rows.append(self.edge_rows(parent, marker))
        for element in range(len(group.units)):
            for marker in range(3):
                target = group.right_marks[marker][element]
                for value, expected in zip(
                    self.edge_rows(element, marker), self.rows[target]
                ):
                    constraints.add(value ^ expected)

    def evaluate(self, element, vector):
        result = 0
        row = self.rows[element]
        for i in bits(vector):
            result ^= row[self.index[i]]
        return result

    def edge_rows(self, element, marker):
        offset = self.offset + marker * self.dimension
        return tuple(
            self.evaluate(element, vector) ^ (1 << (offset + i))
            for i, vector in enumerate(self.actions[marker])
        )


def pair_constraints(
    group, relations, subgroups, inversion, constraints, targets, cocycle
):
    free = [i for i in range(len(group.units)) if i not in relations.rows]
    singleton = [relations.reduce(1 << i) for i in range(len(group.units))]

    @cache
    def action(element):
        perm = group.left_action(element)
        return {i: singleton[perm[i]] for i in free}

    def apply(element, vector):
        table = action(element)
        result = 0
        for i in bits(vector):
            result ^= table[i]
        return result

    @cache
    def fixed(element):
        pivots = {}
        kernel = []
        for i in free:
            value = 1 << i
            image = value ^ action(element)[i]
            while image:
                pivot = image.bit_length() - 1
                if pivot not in pivots:
                    pivots[pivot] = image, value
                    break
                old_image, old_value = pivots[pivot]
                image ^= old_image
                value ^= old_value
            else:
                kernel.append(value)
        spanning = Span()
        for i in free:
            spanning.add((1 << i) ^ action(element)[i])
        norm_image = list(spanning.rows.values())
        extra = [vector for vector in kernel if spanning.add(vector)]
        return norm_image, extra

    @cache
    def adjoint(value):
        return relations.reduce(permute(value, inversion))

    count = 0
    for _, reflections in representatives(group, subgroups):
        h, k = reflections[:2]
        r = group.multiply(h, k)
        assert group.multiply(r, r) != 0
        image_h, extra_h = fixed(h)
        image_k, extra_k = fixed(k)
        image_k = [apply(h, vector) for vector in image_k]
        extra_k = [apply(h, vector) for vector in extra_k]
        if cocycle is not None:
            r_squared = group.multiply(r, r)
            for x in image_h + extra_h + image_k + extra_k:
                constraints.add(cocycle.evaluate(r, x ^ apply(r_squared, x)))

        # Q vanishes on each fixed summand. A polarized cross term
        # vanishes whenever either input lies in its reflection norm image.
        for y in extra_k:
            moved = apply(r, y) ^ apply(inversion[r], y)
            column = {g: apply(inversion[g], moved) for g in free}
            for x in extra_h:
                polarized = 0
                for g in bits(x):
                    polarized ^= column[g]
                constraints.add(polarized ^ adjoint(polarized))
        count += 1
        if count % 16 == 0:
            print(
                "Pair tests and constraint rank:",
                count,
                len(constraints.rows),
                flush=True,
            )
        if all(not constraints.reduce(row) for row in targets):
            return count
    return count


def marked_skew_examples(group, relations, inversion):
    for word in product(range(3), repeat=7):
        if any(a == b for a, b in zip(word, word[1:])):
            continue
        vector = relations.reduce(1)
        for marker in word:
            vector = relations.reduce(
                vector ^ permute(vector, group.left_marks[marker])
            )
        evaluate = relations.reduce(vector ^ permute(vector, inversion))
        if evaluate:
            yield (
                "skew commutator",
                "".join(str(i + 1) for i in word),
                vector,
                evaluate,
            )


def print_witness(group, constraints, examples):
    for kind, marker, vector, evaluation in examples:
        remainder = constraints.reduce(evaluation)
        if not remainder:
            continue
        assignment = remainder & -remainder
        for pivot, row in sorted(constraints.rows.items()):
            if (row & assignment).bit_count() % 2:
                assignment ^= 1 << pivot
        assert all(
            (row & assignment).bit_count() % 2 == 0 for row in constraints.rows.values()
        )
        assert (evaluation & assignment).bit_count() % 2 == 1
        print("Explicit class-nine evaluation:", kind, marker, flush=True)
        print("Degree-seven vector (bitset, hex):", format(vector, "x"), flush=True)
        print(
            "Parameter assignment (bitset, hex):", format(assignment, "x"), flush=True
        )
        labels = [i for i in bits(assignment) if i < len(group.units)]
        print("Lambda coordinates set to one:", labels, flush=True)
        print("Lambda basis words:", [group.words[i] for i in labels], flush=True)
        return


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--twisted", action="store_true")
    options = parser.parse_args()
    group = Group()
    subgroups = group.dihedrals()
    relations = residual_module(group, subgroups)
    layer, dimensions = augmentation_layer(group, relations, 7)
    print("Augmentation dimensions through degree seven:", dimensions, flush=True)
    inversion = inverses(group)

    constraints = Span()
    for row in relations.rows.values():
        constraints.add(relations.reduce(permute(row, inversion)))
    dimension = dimensions[0] - len(constraints.rows)
    assert dimension == dimensions[0], "Expected a star-stable relation ideal"
    print("Invariant bilinear form dimension:", dimension, flush=True)
    constraints.add(relations.reduce(1))
    print(
        "With square-one first marker:",
        dimensions[0] - len(constraints.rows),
        flush=True,
    )

    target = Span()
    examples = []
    for row in layer:
        evaluation = relations.reduce(row ^ permute(row, inversion))
        target.add(constraints.reduce(evaluation))
        examples.append(("skew", None, row, evaluation))
    print("Independent degree-seven skew evaluations:", len(target.rows), flush=True)
    cocycle = None
    parameter_count = dimensions[0]
    if options.twisted:
        cocycle = Cocycle(group, relations, constraints)
        parameter_count += 3 * dimensions[0]
        print(
            "Dimension after cocycle consistency:",
            parameter_count - len(constraints.rows),
            flush=True,
        )
        for row in layer:
            for marker in (marks[0] for marks in group.right_marks):
                evaluation = cocycle.evaluate(marker, row)
                target.add(constraints.reduce(evaluation))
                examples.append(("cocycle", marker, row, evaluation))
        print("Independent combined top evaluations:", len(target.rows), flush=True)

    tested = pair_constraints(
        group,
        relations,
        subgroups,
        inversion,
        constraints,
        target.rows.values(),
        cocycle,
    )
    remaining = Span()
    for row in target.rows.values():
        remaining.add(constraints.reduce(row))
    print("Conservative pair tests processed:", tested, flush=True)
    print(
        "Dimension of parameter space after processed tests:",
        parameter_count - len(constraints.rows),
        flush=True,
    )
    print("Surviving degree-seven evaluations:", len(remaining.rows), flush=True)
    if remaining.rows:
        print_witness(
            group,
            constraints,
            list(marked_skew_examples(group, relations, inversion)) + examples,
        )


if __name__ == "__main__":
    main()
