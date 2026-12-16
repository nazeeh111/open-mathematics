"""Finite checks of the restricted universe and the two rounds of comparisons."""
from itertools import product
from unittest import TestCase

from depth import Layered, restricted
from local_tests import Cover, Local
from pointers import Oracle, run, size
from test_signed import transforms


def height(tree):
    return 0 if type(tree) is int else 1+max(height(t) for t in tree[1:])


def direct(system, x):
    """Use primitive incidence and comparisons, without compiled event masks."""
    signs = set()
    used = set()
    for i in system.raw.direct(x):
        j = system.loc[system.owner[i]]
        if any(pair[(x >> (system.raw.dim+t)) & 1] != j
               for t, pair in enumerate(system.pairs) if j in pair):
            continue
        group = j//system.f
        if group in used:
            raise ValueError("two simultaneous winners in one batch")
        used.add(group)
        v = (x >> (system.offset+j*system.g)) % (1 << system.g)
        if v in (0, (1 << system.g)-1):
            signs.add(int(v > 0))
    # Each sign occurs in at most two batches in these fixtures.
    assert system.groups <= 2
    return signs.pop() if len(signs) == 1 else (x >> system.z & 1)


def compare(case):
    members, cluster, listed, bundle, batch, g, selection = case
    raw = Oracle(Cover(3, tuple(frozenset(a) for a in members)), cluster, 2)
    sys = Layered(raw, listed, bundle, batch, g)
    tree = sys.compile(selection)
    depth, leaves = sys.bounds(len(selection))
    assert height(tree) <= depth and size(tree) <= leaves
    values = []
    for x in range(1 << sys.dim):
        expected = direct(sys, x)
        if sys(x) != expected or run(tree, x) != expected or sys(x ^ sys.toggle) == expected:
            raise ArithmeticError("incorrect prediction")
        values.append(expected)
    checks = 0
    for i in range(sys.dim):
        charge = sys.charge(1 << i)
        if len(charge) > 2*bundle:
            raise ArithmeticError("charge budget")
        for j in sys.raw.cover.missed(charge):
            for sign in (0, 1):
                assert sys.events[j, sign][0] & (1 << i) == 0
                checks += 1
    if sys.dim <= 14:
        assert transforms(values) == sys.expansions()
    return (sys.dim, len(values), sum(values), len(sys.bundles), sys.groups,
            height(tree), depth, size(tree), checks)


# These use deliberately short tags for exhaustive examination.
CASES = (
    # Distinct primary and secondary eliminations, including a 3-cycle.
    (((0,), (1,), (2,)), 2, (0, 1, 2), 1, 3, 1, (0, 1, 2)),
    # An owner outside the cover, a shared representative and an incomplete bundle.
    (((0, 1), (0, 2), (1, 2)), 2, (0, 1, 2), 2, 2, 2, (1, 2)),
    # Two batches, with a nonconstant marker blocking a name.
    (((0, 2), (1,), (2,)), 2, (0, 1, 2), 1, 2, 2, (0, 1, 2)),
    # Two different eligible elements owned by the same row.
    (((0,), (0, 1), (1, 2)), 2, (0, 1), 2, 1, 2, (0, 2)),
)


def masks():
    # Each forbidden pair is a clause, and each allowed block has one position.
    clauses = tuple(((-1 if x & 1 else 1), (-2 if x & 2 else 2)) for x in range(4))
    checked = 0
    for selected in range(16):
        f = tuple(c for j, c in enumerate(clauses) if selected >> j & 1)
        ins = Local(2, f, (1, 2), ((0,), (1,)), 3, ((0,), (2,)))
        cover, listed, tests = restricted(ins, cap=2, limit=1)
        for rows, test in zip(cover.members, tests):
            assert not any(ins.passes(x, test) for x in range(4))
            assert (test.blocks and rows.intersection(listed)) or (not test.blocks and not rows)
        for x in range(4):
            if not (selected >> x & 1):
                assert not cover.missed(ins.assignment(x))
        for which in range(1 << ins.rows):
            chosen = {i for i in range(ins.rows) if which >> i & 1}
            if any(sum(w.bit_count() for w in group) > 1 for group in ins.masks(chosen)):
                continue
            ok = any(not (selected >> x & 1) and set(ins.assignment(x)) <= chosen for x in range(4))
            assert ok == (not cover.missed(chosen))
            checked += 1
    return checked


class Depth(TestCase):
    def test_layers(self):
        for case in CASES:
            with self.subTest(case=case):
                _, points, mass, *_ = compare(case)
                self.assertEqual(points, 2*mass)

    def test_restricted(self):
        self.assertEqual(masks(), 256)

    def test_missing_owner(self):
        with self.assertRaises(ValueError):
            Layered(Oracle(Cover(2, (frozenset({1}),)), 2), {0}, 1, 1)

    def test_exact_sizes(self):
        # The full widths can be checked on selected paths without unrolling.
        target = Layered(Oracle(Cover(3, tuple(frozenset({i}) for i in range(3))), 2),
                         range(3), 1, 3)
        for i, (m, w) in target.events.items():
            for extra in (0, (1 << target.dim)-1):
                x = (extra & ~m) | w
                questions = []

                def ask(j):
                    questions.append(j)
                    return (x >> j) & 1

                self.assertEqual(target.predict((0, 1, 2), ask), direct(target, x))
                self.assertIn(i, target.activations(x))
                self.assertLessEqual(len(questions), target.bounds(3)[0])


if __name__ == "__main__":
    for case in CASES:
        print(compare(case))
    print("Formula and light-mask pairs checked", masks())
