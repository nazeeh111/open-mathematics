"""Exact irreducible quaternionic input with both OP circles subcritical.

This standard-library checker uses the fixed quaternion conventions and
linear algebra helpers of spin-fixture.py. Every input and calculation is
rational. For both (I,W,V) and (I,W*,V*) it proves

    n^T ((I+R_W+R_V)^T(I+R_W+R_V)-I) n < -||n||^2/5

on the entire nonzero orthogonality-preserving quaternionic projector kernel.
Consequently ||n+R_W n+R_V n||^2 < 4/5 for every admissible unit n.

The subcritical branch completion theorem in spin-completion.md then supplies a
finite three-message protocol. The strict inequality also excludes a hollow
ray in either one-way direction: any hollow x generates the quaternionic
OP plane span(x,Theta x), where the three imaginary overlaps are coplanar
and the squared parameter would equal one.

The final cubic-minor check sharpens the communication count. If a Bob reply
lets Alice finish on her qubit, every rank-one refinement of that reply must
annihilate a label. For a vector in that label's quaternionic support
complement, its Kramers-paired projector average is a scalar multiple of the
whole complementary support projection. Averaging a complete reply POVM
therefore requires zero in the convex hull of the three support Bloch
vectors. Here their ten 3-by-3 minors have no simultaneous projective root
on either OP kernel, so the vectors are always linearly independent.

Consequently exactly three messages are needed within the class starting
with a quaternionic projective measurement, in either direction. A general
first instrument might still admit a two-message protocol; this checker
does not exclude that larger class or address its optimum.
"""

from fractions import Fraction
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations, permutations
from pathlib import Path


HELPER_PATH = Path(__file__).with_name('spin-fixture.py')
HELPER_SPEC = spec_from_file_location('spin_fixture_exact_helpers', HELPER_PATH)
assert HELPER_SPEC is not None and HELPER_SPEC.loader is not None
helper = module_from_spec(HELPER_SPEC)
HELPER_SPEC.loader.exec_module(helper)


def trim_polynomial(coefficients):
    result = list(coefficients)
    while result and result[-1] == 0:
        result.pop()
    return result


def polynomial_product(left, right):
    result = [Fraction(0)] * (len(left)+len(right)-1)
    for i, x in enumerate(left):
        for j, y in enumerate(right):
            result[i+j] += x*y
    return trim_polynomial(result)


def polynomial_remainder(dividend, divisor):
    remainder = trim_polynomial(dividend)
    divisor = trim_polynomial(divisor)
    assert divisor
    while remainder and len(remainder) >= len(divisor):
        degree = len(remainder)-len(divisor)
        factor = remainder[-1]/divisor[-1]
        for i, coefficient in enumerate(divisor):
            remainder[degree+i] -= factor*coefficient
        remainder = trim_polynomial(remainder)
    return remainder


def polynomial_gcd(left, right):
    left = trim_polynomial(left)
    right = trim_polynomial(right)
    while right:
        left, right = right, polynomial_remainder(left, right)
    if not left:
        return []
    return [coefficient/left[-1] for coefficient in left]


def assert_no_dependent_support_triple(kernel, rotations):
    """Check the ten binary cubic minors of [n,R_W n,R_V n].

    With n=a*kernel[0]+b*kernel[1], dehomogenize a=1. A constant
    polynomial gcd excludes every common finite root, even over C.
    The coefficient of b^3 checks the omitted point a=0 separately.
    """
    images = [
        [[sum(rotation[row][j]*kernel[column][j] for j in range(5))
          for column in range(2)] for row in range(5)]
        for rotation in rotations
    ]
    minors = []
    for rows in combinations(range(5), 3):
        coefficients = [Fraction(0)]*4
        for permutation in permutations(range(3)):
            inversions = sum(permutation[i] > permutation[j]
                             for i in range(3) for j in range(i+1, 3))
            term = [Fraction((-1)**inversions)]
            for i, column in enumerate(permutation):
                term = polynomial_product(term, images[column][rows[i]])
            for degree, coefficient in enumerate(term):
                coefficients[degree] += coefficient
        minors.append(coefficients)
    assert len(minors) == 10
    common_divisor = []
    for minor in minors:
        common_divisor = polynomial_gcd(common_divisor, minor)
    assert common_divisor == [Fraction(1)], 'common finite dependence root'
    assert any(minor[3] != 0 for minor in minors), 'dependence at infinity'


def fixture_encodings():
    """Return the exact normalized quaternionic matrices I,W,V."""
    zero = helper.ZERO
    w = helper.quaternion_matrix_scale(
        Fraction(1, 17), (((-15, 8, 0, 0), zero), (zero, (15, -8, 0, 0)))
    )
    v = helper.quaternion_matrix_scale(
        Fraction(1, 90),
        (((0, -27, 27, 0), (-56, -53, 11, 24)),
         ((-56, 11, -53, 24), (0, -27, 27, 0))),
    )
    return helper.IDENTITY, w, v


def verify_subcritical_direction(w, v, name):
    product = helper.quaternion_matrix_product
    adjoint = helper.quaternion_matrix_adjoint
    real_trace = helper.real_quaternion_trace
    real_product = helper.rational_matrix_product
    relatives = (w, v, product(adjoint(w), v))
    constraints = [
        [real_trace(product(gamma, relative)) for gamma in helper.GAMMA]
        for relative in relatives
    ]
    kernel = helper.rational_null_space(constraints)
    assert len(kernel) == 2
    assert all(
        sum(row[i]*vector[i] for i in range(5)) == 0
        for row in constraints for vector in kernel
    )

    rotations = tuple(helper.adjoint_rotation(gate)
                      for gate in (helper.IDENTITY, w, v))
    identity_five = [[Fraction(i == j) for j in range(5)] for i in range(5)]
    for rotation in rotations:
        assert real_product(helper.transpose(rotation), rotation) == identity_five
    total = [[sum(rotation[i][j] for rotation in rotations) for j in range(5)]
             for i in range(5)]
    greater_matrix = real_product(helper.transpose(total), total)
    for i in range(5):
        greater_matrix[i][i] -= 1
    kernel_transpose = helper.transpose(kernel)
    restricted = real_product(real_product(kernel, greater_matrix), kernel_transpose)
    gram = real_product(kernel, kernel_transpose)
    helper.assert_positive_definite_two_by_two(gram)
    # For n=N^T a, this is a^T(-N M N^T - N N^T/5)a > 0.
    margin = [[-restricted[i][j] - gram[i][j]/5 for j in range(2)]
              for i in range(2)]
    helper.assert_positive_definite_two_by_two(margin)
    print(name + ': exact OP kernel dimension 2; -M|K - Gram/5 is positive definite.')
    assert_no_dependent_support_triple(kernel, rotations)
    print(name + ': ten binary cubic minors have gcd 1 and no root at infinity.')


def main():
    identity, w, v = fixture_encodings()
    product = helper.quaternion_matrix_product
    adjoint = helper.quaternion_matrix_adjoint
    real_trace = helper.real_quaternion_trace
    assert product(w, adjoint(w)) == identity
    assert product(v, adjoint(v)) == identity
    assert real_trace(w) == real_trace(v) == real_trace(product(adjoint(w), v)) == 0
    # W's complex eigenvalues are +/-(-15+/-8i)/17, all distinct.
    # V is entrywise nonzero in the complex representation, so the common
    # complex commutant is scalar and the input is irreducible.
    assert all(any(value[:2]) and any(value[2:]) for row in v for value in row)
    print('Verified exact rational quaternionic unitary input and irreducibility.')
    verify_subcritical_direction(w, v, 'Alice first')
    verify_subcritical_direction(adjoint(w), adjoint(v), 'Bob first (inverse encoding)')
    print('Both OP circles and both complementary branches satisfy squared parameter < 4/5.')
    print('The input has no hollow ray in either direction and satisfies the subcritical completion hypotheses.')
    print('No quaternionic projective first measurement can finish with only one reply.')


if __name__ == '__main__':
    main()
