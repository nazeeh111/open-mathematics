"""Test equivariant bilinear lifts with the even square-vertex module."""

from bilinear_residual import Group, Span, augmentation_layer, inverses, residual_module
from first_residual_module import bits, permute

MARKED_ACTIONS = (
    tuple(range(4)),
    tuple((-v) % 4 for v in range(4)),
    tuple((1 - v) % 4 for v in range(4)),
)


def vertex_actions(group):
    actions = []
    for word in group.words:
        move = tuple(range(4))
        for marker in reversed(word):
            move = tuple(MARKED_ACTIONS[marker][i] for i in move)
        actions.append(move)
    assert all(
        tuple(actions[g][i] for i in MARKED_ACTIONS[marker]) == actions[h]
        for marker, edges in enumerate(group.right_marks)
        for g, h in enumerate(edges)
    )
    return actions


def main():
    group = Group()
    relations = residual_module(group, group.dihedrals())
    layer, dimensions = augmentation_layer(group, relations, 7)
    preceding, _ = augmentation_layer(group, relations, 6)
    inversion = inverses(group)
    actions = vertex_actions(group)
    left = [next(g for g, p in enumerate(actions) if p[0] == j) for j in range(4)]
    right = [inversion[g] for g in left]
    label = [actions[gi][0] for gi in inversion]
    size = len(group.units)
    singleton = [relations.reduce(1 << i) for i in range(size)]
    k_inverse = [group.multiply(right[label[g]], gi) for g, gi in enumerate(inversion)]

    def form(u, v):
        result = 0
        for g in bits(u):
            action = group.left_action(k_inverse[g])
            shift = size * label[g]
            for j in bits(v):
                result ^= singleton[action[j]] << shift
        return result

    def act(g, vector):
        return relations.reduce(permute(vector, group.left_action(g)))

    def coordinates(u, v):
        return [form(act(t, u), act(t, v)) for t in right]

    def total(values):
        a, b, c, d = values
        return a ^ b ^ c ^ d

    def skew(w):
        return [a ^ b for a, b in zip(coordinates(w, 1), coordinates(1, w))]

    constraints = Span()
    columns = [
        [
            singleton[group.multiply(k_inverse[g], t)] << (size * label[g])
            for g in range(size)
        ]
        for t in right
    ]
    for relation in relations.rows.values():
        for table in columns:
            row = 0
            for g in bits(relation):
                row ^= table[g]
            constraints.add(row)
    print(
        "Invariant scalar dimension:",
        4 * dimensions[0] - len(constraints.rows),
        flush=True,
    )

    free = [g for g in range(size) if g not in relations.rows]
    # The trace is H-invariant, so it suffices to test its first argument on e
    # and its second argument on a basis of V.
    for g in free:
        constraints.add(total(coordinates(1, 1 << g)))
    print(
        "Even-output form dimension:",
        4 * dimensions[0] - len(constraints.rows),
        flush=True,
    )

    def difference(values, action):
        return [values[j] ^ values[action[j]] for j in range(4)]

    # Independent coordinate functionals of I^2 on the even module are
    # invariant, as checked below. Use symbolic inputs in an even basis.
    generic = [1, 2, 4, 7]
    second_action = {
        row
        for h in MARKED_ACTIONS
        for k in MARKED_ACTIONS
        for row in difference(difference(generic, h), k)
        if row
    }
    assert all(
        not any(difference(difference(difference(generic, h), k), m))
        for h in MARKED_ACTIONS
        for k in MARKED_ACTIONS
        for m in MARKED_ACTIONS
    )
    print("Second-action coordinate functionals:", sorted(second_action), flush=True)

    def independent(rows):
        target = Span()
        for row in rows:
            target.add(constraints.reduce(row))
        return len(target.rows)

    wt10_skew = []
    for w in layer:
        values = skew(w)
        for h in MARKED_ACTIONS:
            wt10_skew.extend(difference(values, h))
    wt10_lift = []
    for w in preceding:
        values = skew(w)
        for h in MARKED_ACTIONS:
            for k in MARKED_ACTIONS:
                wt10_lift.extend(difference(difference(values, h), k))
    print(
        "Even-output top skew and lift ranks:",
        independent(wt10_skew),
        independent(wt10_lift),
        flush=True,
    )
    for row in coordinates(1, 1):
        constraints.add(row)
    print(
        "After marker equations:", 4 * dimensions[0] - len(constraints.rows), flush=True
    )

    print(
        "The same ranks after marker equations:",
        independent(wt10_skew),
        independent(wt10_lift),
        flush=True,
    )


if __name__ == "__main__":
    main()
