"""Test degree-ten targets for universal bilinear outputs annihilated by I^3."""

from itertools import product

from bilinear_residual import Group, Span, augmentation_layer, residual_module
from first_residual_module import bits
from tensor_bilinear import tensor


def apply(action, vector):
    result = 0
    for i in bits(vector):
        result ^= action[i]
    return result


def rank_modulo(rows, relations):
    basis = Span()
    for row in rows:
        basis.add(relations.reduce(row))
    return len(basis.rows)


def main():
    group = Group()
    module = residual_module(group, group.dihedrals())
    top, dimensions = augmentation_layer(group, module, 7)
    preceding, _ = augmentation_layer(group, module, 6)
    dimension = dimensions[0]
    free = [i for i in range(len(group.units)) if i not in module.rows]
    coordinate = {i: j for j, i in enumerate(free)}

    def compact(row):
        result = 0
        for i in bits(module.reduce(row)):
            result |= 1 << coordinate[i]
        return result

    singleton = [compact(1 << g) for g in range(len(group.units))]
    e = singleton[0]
    top = [compact(row) for row in top]
    preceding = [compact(row) for row in preceding]
    generators = [[singleton[action[i]] for i in free] for action in group.left_marks]
    id_action = [1 << i for i in range(dimension)]

    def skew(left, right):
        return tensor(left, right, dimension) ^ tensor(right, left, dimension)

    top_rows = Span()
    lift_rows = Span()
    for first in generators:
        first_e = apply(first, e)
        for w in top:
            assert apply(first, w) == w
            top_rows.add(skew(w, e ^ first_e))
        for second in generators:
            second_e = apply(second, e)
            for w in preceding:
                fw, sw = apply(first, w), apply(second, w)
                lift_rows.add(
                    skew(w, e)
                    ^ skew(fw, first_e)
                    ^ skew(sw, second_e)
                    ^ skew(apply(first, sw), apply(first, second_e))
                )
    print(
        "Raw skew and lift target ranks:",
        len(top_rows.rows),
        len(lift_rows.rows),
        flush=True,
    )

    relations = Span()
    for ge in singleton:
        relations.add(tensor(ge, ge, dimension))

    for word in product(range(3), repeat=3):
        if word[0] == word[1] or word[1] == word[2]:
            continue
        actions = [id_action]
        for marker in reversed(word):
            first = generators[marker]
            actions += [[apply(first, value) for value in action] for action in actions]
        for i in reversed(range(dimension)):
            for j in reversed(range(dimension)):
                value = 0
                for action in actions:
                    value ^= tensor(action[i], action[j], dimension)
                relations.add(value)
        ranks = (
            rank_modulo(top_rows.rows.values(), relations),
            rank_modulo(lift_rows.rows.values(), relations),
        )
        print(
            "Operator word, relation rank, target ranks:",
            word,
            len(relations.rows),
            ranks,
            flush=True,
        )
        if ranks == (0, 0):
            print("Both degree-ten tests vanish in the full quotient.", flush=True)
            return
    print(
        "Final quotient dimension and target ranks:",
        dimension**2 - len(relations.rows),
        ranks,
        flush=True,
    )


if __name__ == "__main__":
    main()
