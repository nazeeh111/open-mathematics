"""Compute dihedral norm constraints for the first marked residual quotient."""

import argparse
from collections import deque
from functools import cache

from normal_closure import load_model


class Group:
    def __init__(self):
        model = load_model("lower_bound.py", "--pairs")
        product = model["unit_product"]
        self.units = [(0,) * 5]
        marks = [(1 << i, 0, 0, 0, 0) for i in range(3)]
        index = {self.units[0]: 0}
        self.words = [()]
        self.right_marks = [[], [], []]
        for i, unit in enumerate(self.units):
            for mark, generator in enumerate(marks):
                next_unit = product(unit, generator)
                if next_unit not in index:
                    index[next_unit] = len(self.units)
                    self.units.append(next_unit)
                    self.words.append(self.words[i] + (mark,))
                self.right_marks[mark].append(index[next_unit])
        if len(self.units) != 2048:
            raise RuntimeError("The exact rank-three model should have order 2048")
        self.left_marks = [
            [index[product(mark, unit)] for unit in self.units] for mark in marks
        ]
        self.involutions = [
            x for x in range(1, len(self.units)) if self.multiply(x, x) == 0
        ]

    def multiply(self, a, b):
        for mark in self.words[b]:
            a = self.right_marks[mark][a]
        return a

    @cache
    def left_action(self, element):
        action = tuple(range(len(self.units)))
        for marker in reversed(self.words[element]):
            marking = self.left_marks[marker]
            action = tuple(marking[i] for i in action)
        return action

    def reflection_tests(self, subgroups):
        unseen = set(subgroups)
        while unseen:
            representative = min(unseen)
            unseen.remove(representative)
            queue = [representative]
            for subgroup in queue:
                for left, right in zip(self.left_marks, self.right_marks):
                    conjugate = tuple(sorted(right[left[i]] for i in subgroup))
                    if conjugate in unseen:
                        unseen.remove(conjugate)
                        queue.append(conjugate)
            rotations, reflections = subgroups[representative]
            yield rotations, reflections[0]
            yield rotations, reflections[1]

    def dihedrals(self):
        subgroups = {}
        for i, h in enumerate(self.involutions):
            for k in self.involutions[:i]:
                hk = self.multiply(h, k)
                square = self.multiply(hk, hk)
                if square == 0:
                    continue
                cube = self.multiply(square, hk)
                rotations = (0, hk, square, cube)
                reflections = tuple(self.multiply(r, h) for r in rotations)
                key = tuple(sorted(rotations + reflections))
                subgroups[key] = (rotations, reflections)
        return subgroups


def bits(row):
    while row:
        low = row & -row
        yield low.bit_length() - 1
        row ^= low


def permute(row, action):
    result = 0
    for i in bits(row):
        result |= 1 << action[i]
    return result


class Span:
    def __init__(self):
        self.rows = {}
        self.new = deque()

    def add(self, row):
        while row:
            pivot = row.bit_length() - 1
            old = self.rows.get(pivot)
            if old is None:
                self.rows[pivot] = row
                self.new.append(row)
                return True
            row ^= old
        return False

    def complete(self, actions):
        while self.new:
            row = self.new.popleft()
            for action in actions:
                self.add(permute(row, action))

    def reduce(self, row):
        left = 0
        while row:
            pivot = row.bit_length() - 1
            old = self.rows.get(pivot)
            if old is None:
                low = 1 << pivot
                left |= low
                row ^= low
            else:
                row ^= old
        return left


def evaluate_lift(group, word, h, k):
    base = 0
    vector = 0
    for marker in word:
        if marker == 0:
            vector ^= 1 << base
        else:
            base = group.multiply(base, h if marker == 1 else k)
    return base, vector


def rank_three_lifts(group):
    # In the local exact G3 table, its first marking is the deleted a.
    # The other two marks generate the local D8.
    h, k = 2, 3
    d8 = {0}
    queue = [0]
    for element in queue:
        for mark in (h, k):
            new = group.multiply(element, mark)
            if new not in d8:
                d8.add(new)
                queue.append(new)
    local_norm = sum(1 << e for e in d8)
    central = group.multiply(group.multiply(h, k), group.multiply(h, k))
    representatives = []
    for base in (h, central):
        for element in group.involutions:
            word = group.words[element]
            actual_base, value = evaluate_lift(group, word, h, k)
            if actual_base != base:
                continue
            action = group.left_action(base)
            difference = permute(value, action) ^ value
            if difference == local_norm:
                representatives.append(word)
                break
        else:
            raise RuntimeError(
                "No genuine lift found for the extra local fixed-vector coset"
            )
    return representatives


def extend_by_lifts(group, subgroups, span, dimension_target):
    witnesses = rank_three_lifts(group)
    for word in witnesses:
        print(
            "Rank-three genuine involution lift:",
            "".join("ahk"[i] for i in word),
            flush=True,
        )
    checked = 0
    for rotations, reflections in subgroups.values():
        generator = rotations[1]
        for h in reflections:
            k = group.multiply(h, generator)
            for word in witnesses:
                base, vector = evaluate_lift(group, word, h, k)
                for other in group.involutions:
                    r = group.multiply(base, other)
                    r2 = group.multiply(r, r)
                    if r2 == 0:
                        continue
                    r3 = group.multiply(r2, r)
                    trace = vector
                    for power in (r, r2, r3):
                        trace ^= permute(vector, group.left_action(power))
                    checked += 1
                    if span.add(trace):
                        span.complete(group.left_marks)
                        dimension = len(group.units) - len(span.rows)
                        print(
                            f"Forced lift trace reduces dimension to {dimension}.",
                            flush=True,
                        )
                        if dimension <= dimension_target:
                            return checked
    return checked


def quotient_tests(group, span, tests):
    free = [x for x in range(len(group.units)) if x not in span.rows]
    singleton = [span.reduce(1 << x) for x in range(len(group.units))]
    failures = []
    failing_tests = 0
    for rotations, reflection in tests:
        reflection_action = group.left_action(reflection)
        rotation_actions = [group.left_action(r) for r in rotations]
        pivots = {}
        previous = len(failures)
        for x in free:
            fixed = singleton[x] ^ singleton[reflection_action[x]]
            trace = 0
            for action in rotation_actions:
                trace ^= singleton[action[x]]
            while fixed:
                pivot = fixed.bit_length() - 1
                old = pivots.get(pivot)
                if old is None:
                    pivots[pivot] = fixed, trace
                    break
                fixed ^= old[0]
                trace ^= old[1]
            if not fixed and trace:
                failures.append(trace)
        if len(failures) > previous:
            failing_tests += 1
    return failing_tests, failures


def augmentation_layers(group, span):
    layer = [1 << x for x in range(len(group.units)) if x not in span.rows]
    dimensions = [len(layer)]
    while layer:
        next_layer = Span()
        for row in layer:
            for action in group.left_marks:
                next_layer.add(span.reduce(row ^ permute(row, action)))
        layer = list(next_layer.rows.values())
        if len(layer) >= dimensions[-1]:
            raise RuntimeError("An augmentation layer did not strictly decrease")
        dimensions.append(len(layer))
    return dimensions


def compare_class_eight(group, span):
    print("Constructing the filtered class-eight model for comparison.", flush=True)
    model = load_model("class8_filtered_lower.py")
    words = model["a"].words
    top_rows = model["toprows"].values()

    @cache
    def translation_word(word):
        if not word:
            return span.reduce(1)
        suffix = translation_word(word[1:])
        return span.reduce(suffix ^ permute(suffix, group.left_marks[word[0]]))

    combined = Span()
    individual = [Span() for _ in range(4)]
    for row in top_rows:
        values = [0] * 4
        for coordinate in bits(row):
            word = words[coordinate]
            if len(word) != 8:
                raise RuntimeError("Expected a pure degree-eight row")
            deleted = word[-1]
            if deleted not in word[:-1]:
                remaining = tuple(i - (i > deleted) for i in word[:-1])
                values[deleted] ^= translation_word(remaining)
        for basis, value in zip(individual, values):
            basis.add(value)
        combined.add(
            sum(value << (len(group.units) * i) for i, value in enumerate(values))
        )
    print(
        "Top ideal image ranks at each deletion:",
        [len(basis.rows) for basis in individual],
    )
    print(
        "Top ideal image rank in the product of the four modules:", len(combined.rows)
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--compare-class-eight",
        action="store_true",
        help="also compare the extra relations of the filtered class-eight model",
    )
    options = parser.parse_args()
    group = Group()
    subgroups = group.dihedrals()
    print(
        f"H has {len(group.involutions)} involutions and {len(subgroups)} dihedral subgroups of order eight.",
        flush=True,
    )
    span = Span()
    for subgroup in subgroups:
        span.add(sum(1 << x for x in subgroup))
    span.complete(group.right_marks)
    dimension = len(group.units) - len(span.rows)
    print(
        f"Dihedral norm span rank: {len(span.rows)}. Module dimension at most {dimension}.",
        flush=True,
    )
    tests = tuple(group.reflection_tests(subgroups))
    original = dict(span.rows)
    while True:
        failed, extra = quotient_tests(group, span, tests)
        dimension = len(group.units) - len(span.rows)
        print(
            f"Dimension {dimension}: {failed} of {len(tests)} reflection trace tests fail.",
            flush=True,
        )
        if not extra:
            break
        for row in extra:
            span.add(row)
        span.complete(group.left_marks)
    print(f"Admissible semidirect quotient order: 2^{dimension + 11}", flush=True)
    dimensions = augmentation_layers(group, span)
    print("Augmentation dimensions dim I^k V:", dimensions, flush=True)
    print(
        "Augmentation factor dimensions:",
        [a - b for a, b in zip(dimensions, dimensions[1:])],
        flush=True,
    )
    forced = Span()
    forced.rows = original
    checked = extend_by_lifts(group, subgroups, forced, dimension)
    upper_dimension = len(group.units) - len(forced.rows)
    print(
        f"Checked {checked} true involution lift traces. Forced upper dimension: {upper_dimension}."
    )
    if upper_dimension != dimension or any(
        span.reduce(row) for row in forced.rows.values()
    ):
        raise RuntimeError(
            "The forced upper dimension did not match the admissible lower bound"
        )
    print(f"Exact first residual quotient order: 2^{dimension + 11}", flush=True)
    if options.compare_class_eight:
        compare_class_eight(group, span)


if __name__ == "__main__":
    main()
