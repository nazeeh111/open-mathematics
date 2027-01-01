"""Independent finite checks for votes.py. Run python3 -B check_votes.py."""

from fractions import Fraction as F
from functools import cache
from itertools import combinations_with_replacement, product
from math import ceil

from votes import bounds, learn_paired, learn_unate, predict


def answer(tree, x):
    if type(tree) is int:
        return tree
    return answer(tree[1 + bool(x & tree[0])], x)


def inspect_tree(tree, available, depth, seen):
    if type(tree) is int:
        assert tree in (0, 1)
        return 1
    assert type(tree) is tuple and len(tree) == 3 and id(tree) not in seen
    seen.add(id(tree))
    bit, low, high = tree
    assert depth > 0 and type(bit) is int and bit in available
    return sum(inspect_tree(t, available - {bit}, depth - 1, seen) for t in (low, high))


def run(plan, target, datasets, paired=False):
    """Observe the real calls. Check the written trees against every batch."""
    if paired:
        calls = []

        def centers():
            for x in datasets[0]:
                assert not calls
                yield x
            assert not calls

        def query(x):
            calls.append(x)
            return target[x]

        result = learn_paired(plan, centers(), query)
        flips = [0] + [1 << j for j in range(plan.n)]
        assert calls == [x ^ bit for x in datasets[0] for bit in flips]
    else:
        result = learn_unate(plan, ([(x, target[x]) for x in xs] for xs in datasets))
    assert result.bounds is plan
    assert (result.tree, result.leaves) == (result.stages[-1].tree, result.stages[-1].leaves)
    assert tuple(t.rho for t in result.stages) == (plan.goals[-1:] if paired else plan.goals)
    seen = set()
    bits = {1 << j for j in range(plan.n)}
    for stage, xs in zip(result.stages, datasets, strict=True):
        assert inspect_tree(stage.tree, bits, plan.D, seen) == stage.leaves <= plan.s
        assert stage.mistakes == sum(answer(stage.tree, x) != target[x] for x in xs)
        assert stage.sample_error == F(stage.mistakes, len(xs))
        c = stage.counts
        assert c.written == 2 * stage.leaves - 1
        assert c.rows == len(xs) and c.queries == (len(calls) if paired else 0)
        assert c.states == len(stage.admitted) and c.row_tests == len(xs) * c.states
        assert c.splits == sum(map(len, stage.admitted.values()))
    totals = result.counts
    assert totals.rows == sum(map(len, datasets))
    assert totals.queries == (len(calls) if paired else 0)
    assert totals.written == 2 * len(seen) + len(datasets)
    return result


@cache
def minimum_leaves(truth):
    """Split an entire truth table in every possible coordinate."""
    if not any(truth) or all(truth):
        return 1
    return min(sum(minimum_leaves(tuple(y for x, y in enumerate(truth) if x >> j & 1 == v))
                   for v in (0, 1)) for j in range(len(truth).bit_length() - 1))


def cubes():
    increasing, unate, paired = [], 0, 0
    for n in range(5):
        xs = range(1 << n)
        bits = [1 << j for j in range(n)]
        increasing.append(0)
        for target in product((0, 1), repeat=len(xs)):
            signs = [{target[x | b] - target[x] for x in xs} for b in bits]
            inc = all(-1 not in sign for sign in signs)
            one_sign = all(-1 not in sign or 1 not in sign for sign in signs)
            increasing[-1] += inc
            if not one_sign and n == 4:
                continue
            size = minimum_leaves(target)
            p = bounds(n, size, size, F(1, 4), sample_sizes=len(xs) if n else None)
            masses = {b: F(sum(target[x] != target[x ^ b] for x in xs), len(xs))
                      for b in bits}
            for use_pairs in (False, True):
                if (use_pairs and n == 4 and not inc) or (not use_pairs and not one_sign):
                    continue
                batches = (xs,) if use_pairs else (xs,) * len(p.goals)
                result = run(p, target, batches, use_pairs)
                paired += use_pairs
                unate += not use_pairs
                for stage in result.stages:
                    assert stage.leaves == size and stage.mistakes == 0
                    assert all(predict(stage.tree, x) == target[x] for x in xs)
                    assert stage.root_votes == masses
    assert increasing == [2, 3, 6, 20, 168] and (unate, paired) == (2294, 446)
    print(f"full cubes   {sum(increasing)} increasing, {unate} unate, {paired} paired")


def check_ranks(p, stage, xs, target, h):
    """Integrate h on the whole cube and count strictly better competitors."""
    cube = range(1 << p.n)
    bits = [1 << j for j in range(p.n)]
    paired = h is None
    active = [any(target[x] != target[x ^ b] for b in bits) if paired
              else target[x] != answer(h, x) for x in cube]
    blocks = {}
    if not paired:
        for x in cube:
            node, path = h, ()
            while type(node) is tuple:
                branch = bool(x & node[0])
                path += (branch,)
                node = node[1 + branch]
            if node:
                blocks.setdefault(path, []).append(x)

    expected = {(0, 0): []}
    weak = early = late = terms = intersections = prior_terms = 0
    for d in range(min(p.n, p.D)):
        scores = {}
        for face in expected:
            pins, value = face
            if pins.bit_count() != d:
                continue
            sample = [x for x in xs if x & pins == value]
            free = [b for b in bits if not b & pins]
            terms += len(free) * sum(active[x] for x in sample)
            intersections += len(blocks)
            for block in blocks.values():
                meet = [x for x in block if x & pins == value]
                prior_terms += sum(len({x & b for x in meet}) == 1 for b in free)
            for b in free:
                if paired:
                    changes = sum(target[x] != target[x ^ b] for x in sample)
                    scores[face, b] = F(changes, len(xs))
                else:
                    exact = sum((2 if x & b else -2) * answer(h, x)
                                for x in cube if x & pins == value)
                    delta = sum((2 if x & b else -2) * (target[x] - answer(h, x))
                                for x in sample)
                    scores[face, b] = abs(F(exact, len(cube)) + F(delta, len(xs)))
        if d == 0:
            assert stage.root_votes == {b: scores[(0, 0), b] for b in bits}
        for (face, b), score in scores.items():
            if score * (4 << d) < 3 * p.tau:
                weak += 1
                continue
            if d < p.a:
                ahead = sum(q > score or q == score and f < face
                            for (f, bit), q in scores.items() if bit == b)
                if ahead >= p.K:
                    early += 1
                    continue
            else:
                ahead = sum(q > score or q == score and bit < b
                            for (f, bit), q in scores.items() if f == face)
                if ahead >= p.M:
                    late += 1
                    continue
            expected[face].append(b)
            for v in (0, b):
                expected.setdefault((face[0] + b, face[1] + v), [])
    c = stage.counts
    assert stage.admitted == expected
    assert (c.weak, c.early_dropped, c.late_dropped) == (weak, early, late)
    assert (c.bit_terms, c.intersections, c.prior_terms) == (terms, intersections, prior_terms)


@cache
def all_trees(available):
    """Enumerate concrete fresh trees, including redundant questions."""
    trees = [0, 1]
    for b in (1, 2):
        if b & available:
            sub = all_trees(available - b)
            trees.extend((b, l, r) for l, r in product(sub, repeat=2))
    return trees


def allowed(tree, admitted, pins, value):
    if type(tree) is int:
        return True
    b, l, r = tree
    return (b in admitted[pins, value] and allowed(l, admitted, pins + b, value)
            and allowed(r, admitted, pins + b, value + b))


@cache
def size(tree):
    return 1 if type(tree) is int else size(tree[1]) + size(tree[2])


def check_optimum(p, stage, xs, target):
    feasible = {}
    for pins, value in stage.admitted:
        feasible[pins, value] = [t for t in all_trees(3 - pins) if size(t) <= p.s
                                 and allowed(t, stage.admitted, pins, value)]
    optimum = min((sum(answer(t, x) != target[x] for x in xs), size(t))
                  for t in feasible[0, 0])
    assert (stage.mistakes, stage.leaves) == optimum and stage.tree in feasible[0, 0]
    sizes = {f: len(set(map(size, ts))) for f, ts in feasible.items()}
    assert stage.counts.dp_entries == sum(sizes.values())
    assert stage.counts.dp_trials == sum(
        sizes[pins + bit, value] * sizes[pins + bit, value + bit]
        for (pins, value), bits in stage.admitted.items() for bit in bits)


def small_samples():
    bags = list(combinations_with_replacement(range(4), 3))
    modes = [{}, dict(early_levels=2, face_cap=1), dict(direction_cap=1)]
    plans = [bounds(2, s, s, F(1, 4), sample_sizes=3, **mode)
             for mode in modes for s in range(1, 5)]
    unate = paired = 0
    for target in product((0, 1), repeat=4):
        for batch, s in product(bags, range(1, 5)):
            p = plans[paired % len(plans)]
            assert p.s == s
            stage = run(p, target, (batch,), paired=True).stages[0]
            check_ranks(p, stage, batch, target, None)
            check_optimum(p, stage, batch, target)
            paired += 1
        if target in ((0, 1, 1, 0), (1, 0, 0, 1)):
            continue
        for batches in product(bags, repeat=2):
            p = plans[unate % len(plans)]
            h = 0
            for stage, batch in zip(run(p, target, batches).stages, batches, strict=True):
                check_ranks(p, stage, batch, target, h)
                check_optimum(p, stage, batch, target)
                h = stage.tree
            unate += 1
    assert (unate, paired) == (5600, 1280)
    print(f"sample bags  {unate} two-stage unate, {paired} paired")


def subtraction():
    p = bounds(2, 3, 1, F(1, 4), sample_sizes=(2, 3))
    target = (0, 1, 1, 1)
    first, last = run(p, target, [(0, 1), (0, 1, 2)]).stages
    assert first.tree == (1, 0, 1) and last.tree == (1, (2, 0, 1), 1)
    assert last.root_votes == {1: F(1, 3), 2: F(2, 3)}
    # Zero first predictor gives the raw second-batch votes with identical bounds.
    raw = run(p, target, [(0, 0), (0, 1, 2)]).stages[-1]
    assert raw.root_votes == {1: 0, 2: 0} and raw.tree == 1
    assert [sum(answer(t.tree, x) != y for x, y in enumerate(target))
            for t in (first, raw, last)] == [1, 1, 0]
    print("OR uniform   previous 1/4, raw 1/4, corrected 0")

    # On three bits the second tree cancels both of its own root votes
    # on the third batch. The remaining direction must be asked first.
    p = bounds(3, 4, 1, F(1, 100), sample_sizes=(2, 3, 4, 8))
    target = [int(bool(x)) for x in range(8)]
    batches = [(0, 1), (0, 1, 2), (0, 1, 2, 4), range(8)]
    stages = run(p, target, batches).stages
    assert p.epsilon == F(1, 16) and [t.leaves for t in stages] == [2, 3, 4, 4]
    assert stages[2].root_votes == {1: 0, 2: 0, 4: F(1, 2)}
    h = 0
    for stage, batch in zip(stages, batches, strict=True):
        check_ranks(p, stage, batch, target, h)
        h = stage.tree


def larger_examples():
    xs = range(32)
    majority = [int(x.bit_count() >= 3) for x in xs]
    p = bounds(5, 20, 20, F(1, 4), sample_sizes=32)
    for stage in run(p, majority, [xs, xs]).stages:
        assert (stage.counts.states, stage.counts.splits) == (221, 315)
        assert stage.leaves == 20 and stage.mistakes == 0
    p = bounds(5, 20, 20, F(3, 10), sample_sizes=32, early_levels=2,
               face_cap=1, direction_cap=1)
    asymmetric = [int(bool(x & 1 or x & 2 and (x & 4 or x & 8 and x & 16))) for x in xs]
    for target, paired in product((majority, asymmetric), (False, True)):
        h = None if paired else 0
        for stage in run(p, target, [xs] if paired else [xs, xs], paired).stages:
            check_ranks(p, stage, xs, target, h)
            assert stage.counts.early_dropped and stage.counts.late_dropped
            h = stage.tree
    p = bounds(5, 1 << 64, 1, F(1, 2), sample_sizes=32)
    assert p.a >= 5
    assert run(p, [int(bool(x)) for x in xs], [xs]).leaves == 6
    xs = range(64)
    parity = [x.bit_count() % 2 for x in xs]
    p = bounds(6, 64, 32, F(1, 4), sample_sizes=64)
    stage = run(p, parity, [xs], paired=True).stages[0]
    assert (stage.counts.states, stage.counts.queries) == (729, 448)
    assert stage.leaves == 64 and stage.mistakes == 0
    p = bounds(6, 1, 1, F(3, 4), sample_sizes=64)
    stage = run(p, parity, [xs], paired=True).stages[0]
    assert p.D == 5 and stage.counts.states == 729 - 64
    print("full cubes   majority of five 20 leaves, parity of six 64 leaves")


def parameters():
    budgets = [(1, 1), (13, 1), (1 << 64, 1), (1 << 64, 1 << 12)]
    for n, (s, r), e in product((0, 1, 5, 80), budgets, (F(1, 2), F(3, 10), F(1, 1 << 140))):
        p = bounds(n, s, r, e)
        eps = max(e, F(1, 2 ** (n + 1)))
        assert not p.experimental and p.epsilon == eps and p.tau == eps / (32 * p.D)
        assert p.goals[-1] == eps and F(1, 2) <= p.goals[0] < 1
        assert all(a == 2 * b for a, b in zip(p.goals, p.goals[1:]))
        for exponent, x in [(p.D, 16 * s / eps), (p.L, 128 * p.D ** 2 / eps),
                            (p.Q, 96 * (n + 1) ** 3)]:
            assert 2 ** (exponent - 1) < x <= 2 ** exponent
        assert p.m == min(p.D, next(j for j in range(256) if 2 ** j >= 64 * r * p.D / eps))
        assert p.R == min(p.D, 4 * (p.m + 2)) and p.a == max(0, p.D - 3 * p.m)
        assert p.K == 2 ** (27 * p.D + p.R + 1 + 2 * p.R * p.L) and p.M == ceil(2 * p.D / p.tau)
        assert p.samples == tuple(ceil(1048576 * s * p.Q / rho) if n else 1 for rho in p.goals)
    p = bounds(2, 3, 1, F(1, 2), sample_sizes=1792)
    target = (0, 0, 0, 1)
    for k in (2, 3):
        stage = run(p, target, [[2] * k + [0] * (1792 - k)], paired=True).stages[0]
        assert stage.root_votes[1] == F(k, 1792) and (1 in stage.admitted[0, 0]) == (k == 3)
    stage = run(p, target, [[2] * 1790 + [1, 3]], paired=True).stages[0]
    assert stage.admitted[0, 0] == [1] and stage.admitted[1, 1] == [2]
    p = bounds(2, 1, 1, F(1, 2), sample_sizes=5, direction_cap=1)
    stage = run(p, [1] * 4, [[3, 3, 3, 3, 2]]).stages[0]
    assert stage.root_votes == {1: F(6, 5), 2: 2} and stage.admitted[0, 0] == [2]


def invalid_inputs():
    p = bounds(1, 1, 1, F(1, 2), sample_sizes=1)
    large = bounds(80, 1 << 64, 1, F(1, 2))
    for action in [lambda: bounds(1, 1, 1, 0.5), lambda: bounds(1, 1, 2, F(1, 2)),
                   lambda: bounds(1, 1, 1, F(1, 2), sample_sizes=0),
                   lambda: bounds(1, 1, 1, F(1, 2), face_cap=0),
                   lambda: bounds(1, 1, 1, F(1, 2), early_levels=12),
                   lambda: learn_unate(large, [[]]), lambda: learn_paired(large, [], None),
                   lambda: learn_unate(p, []), lambda: learn_unate(p, [[]]),
                   lambda: learn_unate(p, [[(0, 0)]] * 2),
                   lambda: learn_unate(p, [[(0, 0)] * 2]),
                   lambda: learn_unate(p, [[(1, 2)]]), lambda: learn_unate(p, [[(-1, 0)]]),
                   lambda: learn_paired(p, [0], lambda x: 2),
                   lambda: learn_paired(p, [0, 1], None), lambda: learn_paired(p, [2], None)]:
        try:
            action()
        except ValueError:
            continue
        raise AssertionError("expected rejection")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    parameters()
    invalid_inputs()
    subtraction()
    cubes()
    small_samples()
    larger_examples()
    print("votes checks passed")
