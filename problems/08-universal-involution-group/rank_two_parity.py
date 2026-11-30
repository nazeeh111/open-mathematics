"""Test split four-coordinate parity-action bilinear extensions."""

from bilinear_residual import Group, Span, augmentation_layer, inverses, residual_module
from first_residual_module import bits, permute


def parity_test(group, relations, layer, previous_layer, inversion, weight):
    size = len(group.units)
    labels = {1: (0, 1, 2), 2: (1, 1, 2), 3: (1, 2, 3)}[weight]
    parity = []
    for word in group.words:
        value = 0
        for marker in word:
            value ^= labels[marker]
        parity.append(value)
    assert all(
        parity[g] ^ labels[m] == parity[h]
        for m, edges in enumerate(group.right_marks)
        for g, h in enumerate(edges)
    )
    reps = [parity.index(i) for i in range(4)]
    singleton = [relations.reduce(1 << i) for i in range(size)]
    k_inverse = [
        group.left_action(reps[parity[g]])[gi] for g, gi in enumerate(inversion)
    ]

    def form(u, v):
        result = 0
        for g in bits(u):
            action = group.left_action(k_inverse[g])
            shift = size * parity[g]
            for j in bits(v):
                result ^= singleton[action[j]] << shift
        return result

    def act(element, vector):
        return relations.reduce(permute(vector, group.left_action(element)))

    e = 1
    columns = [
        [
            singleton[group.multiply(k_inverse[g], t)] << (size * parity[g])
            for g in range(size)
        ]
        for t in reps
    ]
    conditions = Span()
    for relation in relations.rows.values():
        for table in columns:
            row = 0
            for g in bits(relation):
                row ^= table[g]
            conditions.add(row)
    degree = 4 * (size - len(relations.rows))
    print(
        "Parity weight, invariant form dimension:",
        weight,
        degree - len(conditions.rows),
        flush=True,
    )

    def skew(w):
        result = []
        for t in reps:
            tw, te = act(inversion[t], w), act(inversion[t], e)
            result.append(form(tw, te) ^ form(te, tw))
        return result

    top_rows = []
    for w in layer:
        values = skew(w)
        for h in range(1, 4):
            for p in range(4):
                top_rows.append(values[p] ^ values[p ^ h])
    lift_rows = []
    for w in previous_layer:
        a, b, c, d = skew(w)
        lift_rows.append(a ^ b ^ c ^ d)

    def rank(rows):
        target = Span()
        for row in rows:
            target.add(conditions.reduce(row))
        return len(target.rows)

    print(
        "Invariant top skew-action and lift ranks:",
        weight,
        rank(top_rows),
        rank(lift_rows),
        flush=True,
    )
    for t in reps:
        conditions.add(form(1 << t, 1 << t))
    print(
        "The same ranks after marker equations:",
        weight,
        rank(top_rows),
        rank(lift_rows),
        flush=True,
    )


def main():
    group = Group()
    relations = residual_module(group, group.dihedrals())
    layer, dimensions = augmentation_layer(group, relations, 7)
    print("Augmentation dimensions:", dimensions, flush=True)
    previous_layer, _ = augmentation_layer(group, relations, 6)
    inversion = inverses(group)
    for weight in (1, 2, 3):
        parity_test(group, relations, layer, previous_layer, inversion, weight)


if __name__ == "__main__":
    main()
