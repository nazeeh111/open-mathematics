"""Test the universal bilinear target modulo its second augmentation layer."""

from bilinear_residual import Group, Span, augmentation_layer, residual_module
from first_residual_module import bits, permute


def tensor(left, right, dimension):
    result = 0
    for i in bits(left):
        result ^= right << (i * dimension)
    return result


def main():
    group = Group()
    module = residual_module(group, group.dihedrals())
    layer, dimensions = augmentation_layer(group, module, 7)
    dimension = dimensions[0]
    free = [i for i in range(len(group.units)) if i not in module.rows]
    coordinate = {i: j for j, i in enumerate(free)}

    def compact(row):
        result = 0
        for i in bits(module.reduce(row)):
            result |= 1 << coordinate[i]
        return result

    e = compact(1)
    top = [compact(row) for row in layer]
    generators = [
        [compact(1 << action[i]) for i in free] for action in group.left_marks
    ]

    def apply(action, vector):
        result = 0
        for i in bits(vector):
            result ^= action[i]
        return result

    targets = Span()
    for action in generators:
        delta = e ^ apply(action, e)
        for w in top:
            assert apply(action, w) == w
            targets.add(tensor(w, delta, dimension) ^ tensor(delta, w, dimension))
    target_rows = list(targets.rows.values())
    print("Raw target rank:", len(target_rows), flush=True)

    relations = Span()
    for g in range(len(group.units)):
        ge = compact(1 << g)
        relations.add(tensor(ge, ge, dimension))
    print("First-marker orbit rank:", len(relations.rows), flush=True)

    for s, first in enumerate(generators):
        for t, second in enumerate(generators):
            if s == t:
                continue
            composed = [apply(first, v) for v in second]
            for i in reversed(range(dimension)):
                for j in reversed(range(dimension)):
                    value = 1 << (i * dimension + j)
                    value ^= tensor(first[i], first[j], dimension)
                    value ^= tensor(second[i], second[j], dimension)
                    value ^= tensor(composed[i], composed[j], dimension)
                    relations.add(value)
            residual = Span()
            for row in target_rows:
                residual.add(relations.reduce(row))
            print(
                "Generator pair, row rank, remaining target rank:",
                s,
                t,
                len(relations.rows),
                len(residual.rows),
                flush=True,
            )
            if not residual.rows:
                print(
                    "All degree-ten skew values vanish in the full quotient.",
                    flush=True,
                )
                return
    print(
        "Final dimension and top action rank:",
        dimension**2 - len(relations.rows),
        len(residual.rows),
        flush=True,
    )


if __name__ == "__main__":
    main()
