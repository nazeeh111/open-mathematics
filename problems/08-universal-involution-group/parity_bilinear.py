"""Test parity-swapped bilinear extensions before imposing the pair law."""

from bilinear_residual import Group, Span, augmentation_layer, inverses, residual_module
from first_residual_module import bits, permute


def parity_test(group, relations, layer, inversion, weight):
    size = len(group.units)
    parity = [sum(i < weight for i in word) % 2 for word in group.words]
    assert all(
        parity[g] ^ (marker < weight) == parity[h]
        for marker, edges in enumerate(group.right_marks)
        for g, h in enumerate(edges)
    )
    t = group.right_marks[0][0]
    singleton = [relations.reduce(1 << i) for i in range(size)]
    left_translate = group.left_action(t)
    # k = g t^p lies in K. Its inverse is t^p g^-1.
    k_inverse = [
        left_translate[gi] if parity[g] else gi for g, gi in enumerate(inversion)
    ]

    def value(u, v):
        result = 0
        for g in bits(u):
            action = group.left_action(k_inverse[g])
            shift = size if parity[g] else 0
            for j in bits(v):
                result ^= singleton[action[j]] << shift
        return result

    e = 1
    te = 1 << t
    columns = [[value(1 << g, v) for g in range(size)] for v in (e, te)]
    conditions = Span()
    for relation in relations.rows.values():
        for table in columns:
            row = 0
            for g in bits(relation):
                row ^= table[g]
            conditions.add(row)
    degree = 2 * (size - len(relations.rows))
    print(
        "Parity weight, invariant form dimension:",
        weight,
        degree - len(conditions.rows),
    )
    target_rows = []
    for w in layer:
        tw = relations.reduce(permute(w, left_translate))
        target_rows.append(value(w, e) ^ value(e, w) ^ value(tw, te) ^ value(te, tw))

    def rank():
        target = Span()
        for row in target_rows:
            target.add(conditions.reduce(row))
        return len(target.rows)

    print("Parity weight, invariant top swap/skew rank:", weight, rank())
    conditions.add(value(e, e))
    conditions.add(value(te, te))
    print("Parity weight, top swap/skew rank after marker equations:", weight, rank())


def main():
    group = Group()
    relations = residual_module(group, group.dihedrals())
    layer, dimensions = augmentation_layer(group, relations, 7)
    print("Augmentation dimensions:", dimensions, flush=True)
    inversion = inverses(group)
    for weight in (1, 2, 3):
        parity_test(group, relations, layer, inversion, weight)


if __name__ == "__main__":
    main()
