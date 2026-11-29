"""Verify a signed-flag correlated protocol with exact rational matrices."""
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations


@dataclass(frozen=True)
class C:
    real: Q = Q(0)
    imag: Q = Q(0)

    def __add__(self, other):
        return C(self.real + other.real, self.imag + other.imag)

    def __mul__(self, other):
        return C(self.real * other.real - self.imag * other.imag,
                 self.real * other.imag + self.imag * other.real)

    def conjugate(self):
        return C(self.real, -self.imag)


def scale(weight, mat):
    return tuple(tuple(C(weight) * a for a in row) for row in mat)


def add(left, right):
    return tuple(tuple(a + b for a, b in zip(row_a, row_b))
                 for row_a, row_b in zip(left, right))


def mul(left, right):
    return tuple(tuple(sum((a * b for a, b in zip(row, col)), C())
                       for col in zip(*right)) for row in left)


def adjoint(mat):
    return tuple(tuple(a.conjugate() for a in col) for col in zip(*mat))


def tensor(left, right):
    return tuple(tuple(a * b for a in row_a for b in row_b)
                 for row_a in left for row_b in right)


def trace(mat):
    return sum((row[index] for index, row in enumerate(mat)), C())


def check_projector(projector, rank):
    assert projector == adjoint(projector)
    assert projector == mul(projector, projector)
    assert trace(projector) == C(rank)


def main():
    i2 = ((C(1), C()), (C(), C(1)))
    x = ((C(), C(1)), (C(1), C()))
    z = ((C(1), C()), (C(), C(-1)))
    i4 = tensor(i2, i2)
    zero4 = scale(0, i4)
    tag_delta = ((C(Q(4, 5), Q(3, 5)), C()),
                 (C(), C(Q(4, 5), Q(-3, 5))))
    tag_gamma = ((C(Q(5, 13)), C(imag=Q(12, 13))),
                 (C(imag=Q(12, 13)), C(Q(5, 13))))
    tags = (i2, mul(tag_delta, tag_delta), mul(tag_delta, tag_gamma))
    unitaries = tuple(tensor(payload, tag) for payload, tag in zip((i2, z, x), tags))
    signed_flags = tuple(scale(sign, tensor(z, mul(mul(tag, x), adjoint(tag))))
                         for sign, tag in zip((1, 1, -1), tags))
    cosine_beta = tags[1][0][0].real
    assert 0 < cosine_beta < 1
    assert mul(tags[1], tags[2]) != mul(tags[2], tags[1])
    endpoint = Q(1) / (2 + 2 * cosine_beta)
    weights = (endpoint, endpoint, 2 * cosine_beta * endpoint)
    assert weights == (Q(25, 64), Q(25, 64), Q(7, 32))
    assert all(weight > 0 for weight in weights) and sum(weights) == 1
    assert all(mul(adjoint(unitary), unitary) == i4 for unitary in unitaries)
    pairs = tuple(combinations(range(3), 2))
    assert all(trace(mul(adjoint(unitaries[j]), unitaries[k])) == C() for j, k in pairs)

    alice_flag = tensor(z, x)  # X is real symmetric, so transposition fixes it.
    alice_projectors = tuple(scale(Q(1, 2), add(i4, scale(sign, alice_flag)))
                             for sign in (1, -1))
    assert add(*alice_projectors) == i4
    for sign, alice_projector in zip((1, -1), alice_projectors):
        check_projector(alice_projector, 2)
        branch = tuple(mul(unitary, alice_projector) for unitary in unitaries)
        assert all(trace(mul(adjoint(state), state)) == C(2) for state in branch)
        assert all(trace(mul(adjoint(branch[j]), branch[k])) == C() for j, k in pairs)

        total = zero4
        for excluded, (weight, flag) in enumerate(zip(weights, signed_flags)):
            support = scale(Q(1, 2), add(i4, scale(-sign, flag)))
            check_projector(support, 2)
            effect = scale(2 * weight, support)
            total = add(total, effect)
            post_effect = tuple(mul(effect, state) for state in branch)
            assert post_effect[excluded] == zero4
            for j, k in pairs:
                assert trace(mul(adjoint(branch[j]), post_effect[k])) == C()
            for label, state in enumerate(branch):
                if label != excluded:
                    probability = trace(mul(adjoint(state), post_effect[label]))
                    assert probability.real > 0 and probability.imag == 0
        assert total == i4
    print("Verified both signed-flag branches, Bob POVM completeness, and every exclusion.")


if __name__ == "__main__":
    main()
