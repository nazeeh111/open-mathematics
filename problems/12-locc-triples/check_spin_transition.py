"""Exact identities for the worked family in spin-transition.md."""
from fractions import Fraction as Q
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations
from pathlib import Path


SPEC = spec_from_file_location('spin_transition_helpers', Path(__file__).with_name('spin-fixture.py'))
assert SPEC is not None and SPEC.loader is not None
helper = module_from_spec(SPEC)
SPEC.loader.exec_module(helper)
ZERO = helper.ZERO
ONE, I, J, K = helper.QUATERNION_BASIS
A, B = Q(3, 5), Q(4, 5)


def weighted_inner(left, right, diagonal):
    values = [helper.quaternion_product(helper.quaternion_conjugate(left[i]), right[i])
              for i in range(2)]
    return helper.quaternion_add(helper.quaternion_scale(diagonal[0], values[0]),
                                 helper.quaternion_scale(diagonal[1], values[1]))


def norm_squared(value):
    return sum(coordinate**2 for coordinate in value)


def gram_data(columns, diagonal):
    norms = [weighted_inner(column, column, diagonal)[0] for column in columns]
    overlaps = {(i, j): weighted_inner(columns[i], columns[j], diagonal)
                for i, j in combinations(range(3), 2)}
    assert all(value[0] == 0 for value in overlaps.values())
    return norms, overlaps


def detector_cubic(columns, diagonal):
    norms, overlaps = gram_data(columns, diagonal)
    result = norms[0]*norms[1]*norms[2]
    for i in range(3):
        other = tuple(j for j in range(3) if j != i)
        result -= norms[i]*norm_squared(overlaps[other])
    return result


def encodings(ell, e):
    assert ell*ell + e*e == 1
    axis = helper.quaternion_add(helper.quaternion_scale(e, I), helper.quaternion_scale(ell, K))
    ai = helper.quaternion_scale(A, I)
    aj = helper.quaternion_scale(A, J)
    real_b = helper.quaternion_scale(B, ONE)
    bk = helper.quaternion_scale(B, axis)
    w = ((ai, real_b), (real_b, ai))
    v = ((aj, helper.quaternion_negate(bk)), (bk, helper.quaternion_negate(aj)))
    gates = (helper.IDENTITY, w, v)
    for gate in gates:
        assert helper.quaternion_matrix_product(gate, helper.quaternion_matrix_adjoint(gate)) == helper.IDENTITY
    for i, j in combinations(range(3), 2):
        relative = helper.quaternion_matrix_product(helper.quaternion_matrix_adjoint(gates[i]), gates[j])
        assert helper.real_quaternion_trace(relative) == 0
    return gates


def main():
    ell, e = Q(4, 5), Q(3, 5)
    gates = encodings(ell, e)
    r = A*A/(B*B*ell)
    assert r == Q(45, 64) and 1-r == Q(19, 64)
    for branch in range(2):
        columns = [tuple(gate[row][branch] for row in range(2)) for gate in gates]
        assert gram_data(columns, (1, 1))[0] == [1, 1, 1]
        assert detector_cubic(columns, (1, 1)) == 2*A*A*(B*B*ell-A*A) == Q(342, 3125)
        effects = ((Q(1), r), (Q(0), 1-r))
        if branch == 1:
            effects = tuple(tuple(reversed(effect)) for effect in effects)
        assert [effects[0][i]+effects[1][i] for i in range(2)] == [1, 1]
        norms_zero, overlaps_zero = gram_data(columns, effects[0])
        norms_one, overlaps_one = gram_data(columns, effects[1])
        assert norms_zero == [1, Q(81, 100), Q(81, 100)]
        assert norms_one == [0, Q(19, 100), Q(19, 100)]
        # The first outcome's imaginary Gram vectors are perpendicular to k.
        assert all(value[3] == 0 for value in overlaps_zero.values())
        # The other outcome kills label 0 and has only i,k overlap left.
        assert overlaps_one[(0, 1)] == overlaps_one[(0, 2)] == ZERO
        assert overlaps_one[(1, 2)][2] == 0
        assert detector_cubic(columns, effects[0]) == 0

    below_ell, below_e = Q(5, 13), Q(12, 13)
    below = encodings(below_ell, below_e)
    columns = [tuple(gate[row][0] for row in range(2)) for gate in below]
    assert detector_cubic(columns, (1, 1)) == -Q(666, 8125) < 0
    assert A*A/(B*B) == Q(9, 16)
    assert 2*A*A*(B*B*Q(9, 16)-A*A) == 0
    print('Verified rational quaternionic encodings and both coordinate branches.')
    print('Verified 45/64 and 19/64 filters, exact weighted overlaps, and outcome probabilities.')
    print('Verified threshold 9/16 and a strict below-threshold detector violation.')


if __name__ == '__main__':
    main()
