"""Test which invariant quadratic forms can occur above the marked V ⋊ H."""
import argparse
from functools import cache

from bilinear_residual import (
    Cocycle, Group, Span, augmentation_layer, bits, inverses, permute,
    representatives, residual_module,
)


def span(rows):
    result = Span()
    for row in rows:
        result.add(row)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--norm-displacements', action='store_true')
    args = parser.parse_args()
    group = Group()
    dihedrals = group.dihedrals()
    relations = residual_module(group, dihedrals)
    inversion = inverses(group)
    assert all(not relations.reduce(permute(row, inversion)) for row in relations.rows.values())
    reduced = [relations.reduce(1 << i) for i in range(len(inversion))]
    free = [i for i in range(len(inversion)) if i not in relations.rows]
    star = [reduced[inversion[i]] for i in range(len(inversion))]
    skew = [reduced[i] ^ star[i] for i in free]
    skews = span(skew)

    # B(u,v) = lambda(u* v). Symmetry and alternation amount to
    # lambda = lambda ◦ * and lambda(1) = 0.
    constraints = span([reduced[0], *skew])
    print('Invariant alternating polar dimension:', len(free) - len(constraints.rows))
    for relation in relations.rows.values():
        support = tuple(bits(relation))
        value = 0
        for i, x in enumerate(support):
            row = group.left_action(inversion[x])
            for y in support[i + 1:]:
                value ^= reduced[row[y]]
        constraints.add(value)
    print('Invariant quadratic dimension, q(e)=0:', len(free) - len(constraints.rows))

    # In an admissible lift, each element of H of order 2 lifts to an
    # involution in its exact marked rank-three subgroup. Pairing it with e
    # forces q(e+h e)=0 by taking the fourth power.
    for h in group.involutions:
        constraints.add(reduced[h])
    print('After e-versus-H involution pair tests:', len(free) - len(constraints.rows))
    print('Invariant-bilinear representable polar dimension:', len(skews.rows))

    layer, _ = augmentation_layer(group, relations, 7)
    top = span(constraints.reduce(w) for w in layer)
    print('Remaining possible polar top rank:', len(top.rows))
    if args.norm_displacements:
        reflection_norm_displacements(group, dihedrals, relations, layer, reduced, free)


def reflection_norm_displacements(group, dihedrals, relations, layer, reduced, free):
    constraints = Span()
    tau = Cocycle(group, relations, constraints)
    parameters = 3 * len(free)
    marks = [edges[0] for edges in group.right_marks]
    targets = [tau.evaluate(h, w) for h in marks for w in layer]
    print('Linear cocycle dimension:', parameters - len(constraints.rows), flush=True)
    print('Initial displacement top rank:', len(span(constraints.reduce(t) for t in targets).rows))

    @cache
    def action(h):
        perm = group.left_action(h)
        return {i: reduced[perm[i]] for i in free}

    def apply(h, vector):
        result = 0
        table = action(h)
        for i in bits(vector):
            result ^= table[i]
        return result

    for count, (_, reflections) in enumerate(representatives(group, dihedrals), 1):
        h, k = reflections[:2]
        r = group.multiply(h, k)
        r_squared = group.multiply(r, r)
        for i in free:
            u = (1 << i) ^ action(h)[i]
            v = action(h)[i] ^ action(r)[i]
            for x in (u, v):
                constraints.add(tau.evaluate(r, x ^ apply(r_squared, x)))
    print('Dihedral conjugacy classes:', count)
    print('Cocycle dimension after exact norm-image tests:', parameters - len(constraints.rows))
    print('Displacement top rank after exact norm-image tests:',
          len(span(constraints.reduce(t) for t in targets).rows))


if __name__ == '__main__':
    main()
