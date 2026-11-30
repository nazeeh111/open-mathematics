"""Rational interval certificate of the orthogonality-preserving Alice plane."""
import json
import sys
from pathlib import Path
from fractions import Fraction as Q
from math import ceil

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from check_joint import (Interval, interval, ZERO, ONE, product,
                         preconditioner, contraction_bound, displacement_bound)
from instance import encodings, adjoint, add, scale

RADIUS = Q(1, 10**8)
PAIRS = ((0, 1), (0, 2), (1, 2))


def trace(matrix):
    return tuple(sum(matrix[i][i][k] for i in range(len(matrix))) for k in range(2))


def matrix_add(a, b):
    return tuple(tuple(add(x, y) for x, y in zip(r, s)) for r, s in zip(a, b))


def adjugate(g):
    return ((g[1][1], scale(-1, g[0][1])),
            (scale(-1, g[1][0]), g[0][0]))


def frames(x, permutation):
    z = tuple(tuple((x[2*i+j], x[4+2*i+j]) for j in range(2)) for i in range(2))
    ident = ((ONE, ZERO), (ZERO, ONE))
    first = ident + z
    second = tuple(tuple(scale(-1, a) for a in row) for row in adjoint(z)) + ident
    def restore(a):
        return tuple(a[permutation.index(i)] for i in range(4))
    return restore(first), restore(second)


def evaluate(x, permutation, relatives, active):
    a, _ = frames(x, permutation)
    g = product(adjoint(a), a)
    w = adjugate(g)
    directions = []
    for index in active:
        dx = [interval(0)] * 8
        dx[index] = interval(1)
        da, _ = frames(dx, permutation)
        # frames() has a constant identity block; derivatives have zero there.
        da = tuple((ZERO, ZERO) if i in permutation[:2] else row for i, row in enumerate(da))
        dg = matrix_add(product(adjoint(da), a), product(adjoint(a), da))
        directions.append((da, adjugate(dg)))
    values, jacobian = [], []
    for r in relatives:
        ar = product(adjoint(a), product(r, a))
        value = trace(product(w, ar))
        gradients = []
        for da, dw in directions:
            dar = matrix_add(product(adjoint(da), product(r, a)),
                             product(adjoint(a), product(r, da)))
            gradients.append(trace(matrix_add(product(dw, ar), product(w, dar))))
        for part in range(2):
            values.append(value[part])
            jacobian.append([gradient[part] for gradient in gradients])
    return values, jacobian


def certified_frames(gates=None):
    data = json.loads(Path(__file__).with_name('projection_seed.json').read_text())
    assert sorted(data['permutation']) == list(range(4))
    assert len(data['active']) == len(set(data['active'])) == 6
    assert all(0 <= i < 8 for i in data['active'])
    assert len(data['coordinates']) == 8 and all(type(i) is int for i in data['coordinates'])
    if gates is None:
        centers, error = encodings()
        gates = tuple(tuple(tuple(tuple(interval(v, error) for v in entry) for entry in row)
                            for row in gate) for gate in centers)
    relatives = [product(adjoint(gates[i]), gates[j]) for i, j in PAIRS]
    x = [Q(i, 10**14) for i in data['coordinates']]
    active = set(data['active'])
    boxes = [interval(v, RADIUS if i in active else 0) for i, v in enumerate(x)]
    residual, _ = evaluate(list(map(interval, x)), data['permutation'], relatives, data['active'])
    _, jacobian = evaluate(boxes, data['permutation'], relatives, data['active'])
    inverse_scale = 10**14
    inverse = preconditioner(jacobian, inverse_scale)
    contraction = contraction_bound(inverse, inverse_scale, jacobian)
    displacement = displacement_bound(inverse, inverse_scale, residual)
    assert contraction < 1 and displacement + contraction * RADIUS < RADIUS
    # Banach supplies the unique exact root in the active-coordinate box.
    # The identity top block makes both graph frames injective and complementary.
    root_radius = Q(ceil(displacement / (1 - contraction) * 10**14), 10**14)
    assert root_radius < RADIUS
    root_box = [interval(v, root_radius if i in active else 0)
                for i, v in enumerate(x)]
    return frames(root_box, data['permutation']), data, contraction, displacement


if __name__ == '__main__':
    _, _, contraction, displacement = certified_frames()
    print(f'Certified Alice plane: contraction {float(contraction):.6g}, displacement {float(displacement):.6g}.')
    print('Both complementary rank-two projections preserve all three orthogonalities.')
