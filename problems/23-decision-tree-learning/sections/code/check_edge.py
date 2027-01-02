"""Exhaust the changing-edge update and the seed search on small examples."""

from itertools import product
from collections import Counter
from edge import learn_exact, least_module, trial_faces, walk, witnesses
from groups import bits, cube, predict
from check_locks import locks, LEFT, RIGHT
from check_switches import increasing, private


def closures():
    checks = 0
    for f in increasing(4):
        live = sum(witnesses(f.__getitem__, 15, 4))
        modules = dict(private(f.__getitem__, 15, 4))
        for p in cube(live):
            if p:
                want = live
                for u in modules:
                    if not p & ~u:
                        want &= u
                assert least_module(f.__getitem__, 15, p, 4, 4) == want
                checks += 1
    print("least modules over 168 increasing tables", checks)


def edge_steps():
    # A central gate shares H with the right gate. Verify the updating
    # trick with changes in both directions, including toward a zero.
    trials = proposals = frozen = 0
    for gate in (locks, lambda x: 1-locks(127 ^ x)):
        for v, start in witnesses(gate, 127, 7).items():
            if v == 64:
                continue
            block = LEFT if v & LEFT else RIGHT
            other = 127 ^ block
            high = other if gate is locks else 0
            end = walk(gate, v, start, other, high)
            assert end & other == high
            assert end & block == start & block
            assert gate(end) == 0 and gate(end | v) == 1
            assert block in dict(private(lambda x: gate(high | x), block, 4))
            frozen += 1

            # Compare all literal trials to the aggregated transition counts.
            rest = 127 ^ v
            all_pins = Counter()
            for flags, values in product(cube(rest), repeat=2):
                x = walk(gate, v, start, flags, values)
                assert gate(x) != gate(x | v)
                proposals += 1
                for mask in cube(rest):
                    all_pins[x & mask, 127 ^ mask] += 1
                    trials += 1
            assert all_pins == trial_faces(gate, 127, v, start, 24)
    print("greedy walks", proposals, "pin trials", trials, "forced exposures", frozen)


def check_trees():
    for f in (locks, lambda x: 1-locks(127 ^ x)):
        result, names = learn_exact(7, 31, f, width=4, rank=2, degree=1, seeds=2)
        assert {LEFT, RIGHT} <= names
        assert result.depth <= 7 and result.leaves == 23
        assert all(predict(result.tree, w) == f(w) for w in cube(127))
        assert result.queries <= 8*31
        print("listed", len(names), "groups, leaves", result.leaves,
              "queries", result.queries, "mistakes 0")


if __name__ == "__main__":
    assert __debug__
    closures()
    edge_steps()
    check_trees()
