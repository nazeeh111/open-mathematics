"""Independent finite checks for signed activations and graph decoding."""
from fractions import Fraction
from itertools import product
from unittest import TestCase

from local_tests import Cover
from pointers import Oracle, run, size
from signed import Signed, gate, compose


def reference(target, x):
    """Use comparison outcomes and pointers directly, no event masks."""
    raw = target.raw
    flags = [set(), set()]
    for j in raw.direct(x):
        row = min(raw.cover.members[j])
        value = (x >> (raw.dim + target.g*row)) % (1 << target.g)
        if value in (0, (1 << target.g)-1):
            flags[int(value > 0)].add(row // raw.cluster)
    # All truth tables below have at most three clusters, numbered
    # 0,1,2. The triple 123 is absent, so weight three gives zero.
    assert raw.p <= 3
    neg, pos = [int(0 < len(v) < 3) for v in flags]
    return (x >> target.z & 1) if neg == pos else pos


def transforms(values):
    """Compute coefficients from values by two different dense transforms."""
    real = values.copy()
    walsh = values.copy()
    dim = len(values).bit_length()-1
    for j in range(dim):
        step = 1 << j
        for x in range(len(values)):
            if x & step:
                y = x ^ step
                real[x] -= real[y]
                walsh[y], walsh[x] = walsh[y]+walsh[x], walsh[y]-walsh[x]
    return ({k: v for k, v in enumerate(real) if v},
            {k: 1 for k, v in enumerate(real) if v % 2},
            {k: Fraction(v, len(values)) for k, v in enumerate(walsh) if v})


def check_cube(rows, members, cluster, width, g):
    cover = Cover(rows, tuple(frozenset(u) for u in members))
    target = Signed(Oracle(cover, cluster, width), g)
    values = [reference(target, x) for x in range(1 << target.dim)]
    if sum(values)*2 != len(values):
        raise ArithmeticError("not balanced")
    for x, y in enumerate(values):
        if target(x) != y or target(x ^ target.toggle) == y:
            raise ArithmeticError("score or involution")
    exact = transforms(values)
    if target.expansions() != exact:
        raise ArithmeticError("coefficient discrepancy")
    selection = cover.optimum()
    tree = target.compile(selection)
    bound = (1 << (len(selection)+1))*((1 << width)*(1+target.width)**2)**target.raw.p
    if size(tree) > bound or any(run(tree, x) != y for x, y in enumerate(values)):
        raise ArithmeticError("compiler")
    # Charge the determined coordinates, with both endpoints of a duel.
    for mask in range(1 << target.dim):
        touched = target.charge(mask | (1 << (target.dim+3)))
        if len(touched) > 2*mask.bit_count():
            raise ArithmeticError("overcharge")
        for j in cover.missed(touched):
            for sign in range(2):
                if mask & target.events[j, sign][0]:
                    raise ArithmeticError("event uses a determined bit")
    collisions = sum(len(target.activations(x)) > 1 for x in range(len(values)))
    return (len(values), sum(values), collisions, size(tree),
            tuple(map(len, exact)), tuple(max(i.bit_count() for i in t) for t in exact))


def nonlinear_example():
    """Use the theorem's full constants. Count the 51-bit example exactly.

    X and Y each consist of a 6-bit pointer above 19 marker bits.
    Our Oracle.width is the actual width 6. The paper upper bound
    W=w(b'+B)=7 gives G=19, so we explicitly choose the latter.
    """
    raw = Oracle(Cover(2, (frozenset({0}), frozenset({1}))), 1)
    W = raw.b+1
    G = W+2*raw.b
    target = Signed(raw, G)
    block = raw.b + G
    mask = (1 << G)-1
    assert (target.dim, W, G, block) == (51, 7, 19, 25)

    def pi(x):
        return x ^ ((1 << 20)-1) ^ ((1 << 22) if x >> 23 == 3 else 0)

    def encode(x, y, z):
        return ((x >> G) | ((y >> G) << raw.b) |
                ((x & mask) << raw.dim) | ((y & mask) << (raw.dim+G)) |
                (z << target.z))

    # pi is an involution since its two controlling bits never change.
    if pi(0) ^ pi(1 << 23) ^ pi(1 << 24) ^ pi(3 << 23) == 0:
        raise ArithmeticError("map became affine")
    X, Y = (0, mask), (1 << G, (1 << G) | mask)
    assert {pi(x) for x in X} == set(Y) and all(pi(pi(y)) == y for y in Y)
    # Each activation forces X in X or Y in Y. In this graph these
    # conditions coincide. Only the two exceptional X values remain.
    determined = encode(0, (1 << block)-1, 1)
    assert target.charge(determined) == frozenset({1})
    for x, z in product(X, (0, 1)):
        word = encode(x, pi(x), z)
        assert len(target.activations(word)) == 2
        assert target(word) == z
    collision = Fraction(2, 1 << block)
    # All translates Y = pi(X) xor c, z=t form a partition. Count
    # statuses from their exact multiplicities, including inactivity.
    choices = [[(vals[0], 1), (vals[1], 1), (vals[0]+1, (1 << block)-2)]
               for vals in (X, Y)]
    bad = errors = volume = 0
    for (x, nx), (y, ny), t in product(*choices, (0, 1)):
        value = encode(x, y, t)
        volume += nx*ny
        bad += nx*ny*int(len(target.activations(value)) > 1)
        errors += nx*ny*(target(value) != t)
    assert volume == 1 << target.dim
    return collision, Fraction(bad, volume), Fraction(errors, volume)


CASES = (
    (2, ((0,), (1,)), 1, 1, 3),
    (3, ((0,), (1,), (2,)), 2, 2, 2),
    (3, ((0, 2), (1,), (0, 1)), 2, 2, 2),
    (3, ((0,), (1,), (2,)), 1, 2, 2),
)


class Expansions(TestCase):
    def test_gate(self):
        for v in product((0, 1), repeat=6):
            self.assertIn(gate(v), (0, 1))
            if sum(v) <= 1:
                self.assertEqual(gate(v), sum(v))
        for length in (1, 2, 6, 7, 31, 36, 37, 45):
            for index in range(-1, length):
                self.assertEqual(compose([int(i == index) for i in range(length)],
                                         gate, 0), int(index >= 0))

    def test_coefficients(self):
        for case in CASES:
            with self.subTest(case=case):
                count, mass, collisions, leaves, terms, degrees = check_cube(*case)
                self.assertEqual(count, 2*mass)
                self.assertGreater(leaves, 1)
                self.assertEqual(degrees[0], degrees[2])
                self.assertLessEqual(degrees[1], degrees[0])

    def test_nonlinear_collision(self):
        conditional, global_mass, error = nonlinear_example()
        self.assertEqual(conditional, Fraction(1, 2**24))
        self.assertEqual(global_mass, Fraction(1, 2**48))
        self.assertLess(global_mass, Fraction(1, 2**34))
        self.assertGreater(conditional, Fraction(1, 2**34))
        self.assertEqual(error, Fraction(1, 2**24) - Fraction(3, 2**50))
        self.assertGreater(error, Fraction(255, 256*2**26))

    def test_bad_cover(self):
        target = Signed(Oracle(Cover(2, (frozenset({0}), frozenset({1}))), 1))
        with self.assertRaises(ValueError):
            target.compile((1,))


if __name__ == "__main__":
    for case in CASES:
        print(case, check_cube(*case))
    print(tuple(map(str, nonlinear_example())))
