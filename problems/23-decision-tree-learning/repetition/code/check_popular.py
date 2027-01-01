"""Independent finite checks of popular.py. Run with python3 -B check_popular.py."""

from dataclasses import dataclass
from fractions import Fraction as Q
from functools import cache
from itertools import accumulate, product
from random import SystemRandom

import popular

EPSILON = Q(1, 2)


@cache
def minimum_sizes(n):
    """Index every Boolean truth table by its mask of positive words.

    For each root coordinate, interleave every pair of smaller truth tables.
    This benchmark has no thresholds, face dictionary or input leaf budget.
    """
    if not n:
        return [1, 1]
    child = minimum_sizes(n - 1)
    sizes = [1 << n] * (len(child) ** 2)
    sizes[0] = sizes[-1] = 1
    for j in range(n):
        bit = 1 << j
        base = [x for x in range(1 << n) if not x & bit]
        low = [sum(((t >> i) & 1) << x for i, x in enumerate(base))
               for t in range(len(child))]
        for a, first in enumerate(child):
            for b, second in enumerate(child):
                t = low[a] | (low[b] << bit)
                sizes[t] = min(sizes[t], first + second)
    return sizes


def unrestricted(n, target):
    """Find all budget optima by Hamming distance to every truth table."""
    count = 1 << n
    exact = [(count + 1, count + 1)] * (count + 1)
    for t, k in enumerate(minimum_sizes(n)):
        exact[k] = min(exact[k], ((t ^ target).bit_count(), k))
    return [(Q(error, count), k) for error, k in accumulate(exact, min)]


@cache
def faces(n):
    """Enumerate the entire ternary cube, including unreachable faces."""
    result = []
    for digits in product((-1, 0, 1), repeat=n):
        fixed = sum(1 << i for i, z in enumerate(digits) if z != -1)
        value = sum(1 << i for i, z in enumerate(digits) if z == 1)
        result.append((fixed, value))
    return sorted(result, key=lambda face: face[0].bit_count())


@dataclass
class Reference:
    graph: dict
    losses: dict
    terms: int
    weak: int
    unpopular: int


def reference(n, labels, words, *, depth=5, tau=Q(1, 320), m=None, edges=True):
    """Test reachability from all possible parents. Use exact rational rates.

    On complete cubes use actual changing edges even for the unate learner.
    On smaller unate samples use the difference of two positive counts.
    """
    graph, losses, global_rate = {}, {}, {}
    bits = [1 << i for i in range(n)]
    terms = weak = unpopular = 0
    for mask, value in faces(n):
        if mask and not any(bit in graph.get((mask ^ bit, value & ~bit), ())
                            for bit in bits if mask & bit):
            continue
        path = mask, value
        graph[path] = []
        d = mask.bit_count()
        inside = [x for x in words if x & mask == value]
        positives = [x for x in inside if labels[x]]
        prob = min(Q(1), Q(2**d * len(positives), len(words)))
        losses[path] = (prob, 1 - prob)
        if d >= depth:
            continue
        for bit in bits:
            if mask & bit:
                continue
            terms += len(inside)
            if edges:
                changes = sum(labels[x] != labels[x ^ bit] for x in inside)
            else:
                high = sum(bool(x & bit) for x in positives)
                changes = 2 * abs(high - (len(positives) - high))
            p = Q(changes, len(words))
            if not mask:
                global_rate[bit] = p
            if min(1, p * 2**d) < 3 * tau / 4:
                weak += 1
            elif m is not None and p < global_rate[bit] / 2**(m + 1):
                unpopular += 1
            else:
                graph[path].append(bit)
    return Reference(graph, losses, terms, weak, unpopular)


def candidates(ref, budget, mask=0, value=0):
    """Enumerate admissible shapes without memoizing or minimizing subtrees."""
    yield min(ref.losses[mask, value]), 1
    if budget > 1:
        for bit in ref.graph[mask, value]:
            for lo, a in candidates(ref, budget - 1, mask + bit, value):
                for hi, b in candidates(ref, budget - a, mask + bit, value + bit):
                    yield (lo + hi) / 2, a + b


def check_counts(run, ref, budget, n, N, paired):
    counts = run.counts
    assert counts.rows == N
    assert counts.queries == (N * (n + 1) if paired else 0)
    assert counts.states == len(ref.graph) <= run.bounds.state_cap
    assert counts.row_tests == N * len(ref.graph)
    assert counts.bit_terms == ref.terms
    assert counts.weak == ref.weak and counts.unpopular == ref.unpopular
    assert counts.splits == sum(map(len, ref.graph.values()))

    # Every size up to a maximum is feasible by pruning sibling leaves.
    # Thus the trial count follows from maxima alone, independently of costs.
    maximum = {}
    trials = 0
    for mask, value in reversed(ref.graph):
        largest = 1
        for bit in ref.graph[mask, value]:
            left = maximum[mask + bit, value]
            right = maximum[mask + bit, value + bit]
            largest = max(largest, left + right)
            trials += left * right
        maximum[mask, value] = min(budget, largest)
    assert counts.dp_entries == sum(maximum.values())
    assert counts.dp_trials == trials


def check_tree(run, ref, words, labels, budget):
    seen = set()

    def visit(node, mask, value, inputs):
        if type(node) is int:
            assert node in (0, 1)
            assert all(popular.predict(run.tree, x) == node for x in inputs)
            return ref.losses[mask, value][node], 1, sum(labels[x] != node for x in inputs)
        assert type(node) is tuple and id(node) not in seen
        seen.add(id(node))
        bit, lo, hi = node
        assert type(bit) is int and bit in ref.graph[mask, value]
        assert not bit & mask and bit.bit_count() == 1
        a, left, x = visit(lo, mask + bit, value, [w for w in inputs if not w & bit])
        b, right, y = visit(hi, mask + bit, value + bit, [w for w in inputs if w & bit])
        return (a + b) / 2, left + right, x + y

    cost, size, errors = visit(run.tree, 0, 0, words)
    assert cost == run.estimated_cost
    assert size == run.leaves == len(seen) + 1 and size <= budget
    assert Q(errors, len(words)) == run.sample_error


def exercise(n, labels, words, s, paired, *, ref=None, optimum=None, m=None, r=None):
    args = dict(s=s, r=s if r is None else r, epsilon=EPSILON, m=m)
    if paired:
        calls = []

        def query(x):
            calls.append(x)
            return labels[x]

        run = popular.learn_paired(n, iter(words), query, **args)
        offsets = [0] + [1 << j for j in range(n)]
        assert calls == [x ^ offset for x in words for offset in offsets]
    else:
        rows = ((x, labels[x]) for x in words)
        run = popular.learn_unate(n, rows, **args)
    assert not run.capped
    D = 5 + (s - 1).bit_length()
    assert run.bounds.depth == D and run.bounds.tau == Q(1, 64 * D)
    if r is None:
        assert run.bounds.m == (D if m is None else m)
    if ref is None:
        ref = reference(n, labels, words, depth=D, tau=Q(1, 64 * D),
                        m=run.bounds.m if run.bounds.m < D else None, edges=paired)
    assert run.admitted == ref.graph
    check_counts(run, ref, s, n, len(words), paired)
    check_tree(run, ref, words, labels, s)
    if optimum is None:
        optimum = min(candidates(ref, s))
    assert (run.estimated_cost, run.leaves) == optimum
    return run


def exhaustive():
    increasing = signed = general = inc_runs = general_runs = 0
    for n in range(5):
        words = range(1 << n)
        for t in range(1 << len(words)):
            labels = tuple((t >> x) & 1 for x in words)
            monotone = all(not labels[x] or labels[x | (1 << i)]
                           for x in words for i in range(n))
            if not monotone and n == 4:
                continue
            # Here D >= 5 and m = D. Every positive conditional influence
            # exceeds every budget's cutoff, so one reference graph suffices.
            ref = reference(n, labels, words)
            truth = unrestricted(n, t)
            if monotone:
                increasing += 1
                for s in range(1, len(words) + 1):
                    for paired in (False, True):
                        exercise(n, labels, words, s, paired, ref=ref, optimum=truth[s])
                        inc_runs += 1
                for flip in range(1, len(words)):
                    mixed = tuple(labels[x ^ flip] for x in words)
                    size = minimum_sizes(n)[t]
                    exercise(n, mixed, words, size, False,
                             ref=reference(n, mixed, words), optimum=(0, size))
                    signed += 1
            if n <= 3:
                general += 1
                for s in range(1, len(words) + 1):
                    exercise(n, labels, words, s, True, ref=ref, optimum=truth[s])
                    general_runs += 1
    assert (increasing, inc_runs, signed) == (199, 5760, 2681)
    assert (general, general_runs) == (278, 2122)
    print(f"Increasing on 0..4 bits, {increasing} targets, {inc_runs} runs over both modes")
    print(f"Unate input complements, {signed} additional target-mask pairs")
    print(f"All functions on 0..3 bits, {general} targets, {general_runs} paired runs")


def popularity():
    words = range(32)
    labels = [int(x.bit_count() >= 3) for x in words]
    reduced = reference(5, labels, words, depth=10, tau=Q(1, 640), m=1)
    shapes = list(candidates(reduced, 20))
    assert len(shapes) == 1446 and min(shapes) == (Q(3, 16), 6)
    for paired in (False, True):
        run = exercise(5, labels, words, 20, paired, m=1, ref=reduced, optimum=min(shapes))
        assert (run.counts.states, run.counts.splits, run.counts.unpopular) == (111, 105, 180)
        # Pin x0=1, x1=x2=0. Bit 3 changes the label only when x4=1.
        assert run.admitted[7, 1] == []
        full = exercise(5, labels, words, 20, paired, optimum=(0, 20))
        assert full.admitted[7, 1] == [8, 16] and full.counts.unpopular == 0
    print("Majority of 5, m=1, 1446 shapes, 180 popularity rejections, optimum 3/16")


def boundaries():
    for paired in (False, True):
        skew = exercise(1, [0, 1], [0, 0, 1], 2, paired)
        assert skew.estimated_cost == Q(1, 6) and skew.sample_error == 0
        clipped = exercise(1, [0, 1], [0, 1, 1], 2, paired)
        assert clipped.estimated_cost == 0

    # At s=2 the conditional cutoff is exactly 1/512.
    for N in (512, 513):
        run = exercise(2, [0, 0, 0, 1], [0] * (N - 1) + [1], 2, True)
        assert run.admitted[0, 0] == ([2] if N == 512 else [])
    parity = [x.bit_count() % 2 for x in range(8)]
    equal = exercise(3, parity, range(8), 8, True, m=1)
    assert equal.admitted[3, 0] == [4]  # p / I = 1/4
    rare = [0] * 1023 + [1]
    on = exercise(2, parity, rare, 2, True, m=5)
    off = exercise(2, parity, rare, 2, True, m=6)
    assert on.admitted[1, 1] == [] and off.admitted[1, 1] == [2]
    assert exercise(2, parity, range(4), 4, False).estimated_cost == Q(1, 2)
    assert exercise(2, parity, range(4), 4, True).estimated_cost == 0
    natural = exercise(2, [0, 0, 0, 1], range(4), 128, False, r=1)
    assert (natural.bounds.depth, natural.bounds.m) == (12, 11)
    print("Skewed samples, clipping, both gate equalities and m=D bypass checked")


def larger():
    for n, s, cost, size in ((6, 64, 0, 64), (7, 1, Q(1, 2), 1)):
        words = range(1 << n)
        labels = [x.bit_count() % 2 for x in words]
        run = exercise(n, labels, words, s, True, optimum=(cost, size))
        assert run.counts.states == (729 if n == 6 else 1611)
        assert max(mask.bit_count() for mask, _ in run.admitted) == min(n, run.bounds.depth)
    print("Parity on 6 bits, 64 explicit leaves. Parity on 7 bits, depth cutoff 5")


def limits():
    params = popular.bounds(3, 2, 1, EPSILON)
    assert params.eta == Q(1, 2**48) and params.examples == 256 * 2**96
    assert params.state_cap == 1 + 18 * 2**337  # D=R=6, L=14
    assert popular.bounds(3, 4, 2, Q(3, 8)).depth == 8
    assert popular.bounds(3, 2, 1, EPSILON, state_cap=2 * params.state_cap) == params
    args = dict(s=4, r=2, epsilon=EPSILON)
    for cap in range(1, 10):
        run = popular.learn_paired(2, range(4), lambda x: x.bit_count() % 2,
                                   state_cap=cap, **args)
        assert run.counts.queries == 12 and run.capped == (cap < 9)
        assert len(run.admitted) == run.counts.states == cap - (cap + 1) % 2
        if run.capped:
            assert run.tree == 0 and run.leaves == 1
            assert run.counts.dp_trials == run.counts.dp_entries == 0
            assert run.estimated_cost == run.sample_error == Q(1, 2)
        else:
            assert run.leaves == 4 and run.counts.splits == 6
    run = popular.learn_unate(2, [(0, 0), (1, 1), (2, 1), (3, 1)], state_cap=1, **args)
    assert run.capped and run.tree == 1 and run.sample_error == Q(1, 4)

    def unused():
        raise AssertionError("unnecessary observation")
        yield 0

    one = popular.learn_paired(0, unused(), lambda x: int(x == 0), **args)
    assert one.tree == one.counts.queries == one.bounds.examples == one.bounds.state_cap == 1
    for bad in (lambda: popular.bounds(-1, 2, 1, EPSILON),
                lambda: popular.bounds(2, 1, 2, EPSILON),
                lambda: popular.bounds(2, 1, 1, Q(1, 3)),
                lambda: popular.bounds(2, 1, 1, EPSILON, m=6),
                lambda: popular.bounds(2, 1, 1, EPSILON, state_cap=0),
                lambda: popular.learn_unate(1, [], **args),
                lambda: popular.learn_unate(1, [(0, 2)], **args),
                lambda: popular.learn_paired(1, [2], lambda x: 0, **args)):
        try:
            bad()
        except ValueError:
            continue
        raise AssertionError("invalid input accepted")
    print("Parameter formulas, state caps 1..9, zero dimensions and invalid inputs checked")


def iid_demo():
    # Independent draws with replacement. Require correctness on the realized
    # data, with no claim that a small draw achieves the theorem's accuracy.
    random = SystemRandom()
    words = [random.getrandbits(4) for _ in range(2048)]
    unate = [int(bool(x & 1 and not x & 2) or bool(x & 4 and not x & 8))
             for x in range(16)]
    general = [int(bool(x & 1) != bool(x & 2)) if x & 4 else int(bool(x & 8))
               for x in range(16)]
    a = exercise(4, unate, words, 6, False)
    b = exercise(4, general, words, 6, True)
    print(f"IID demo, {len(words)} rows, {a.counts.queries} unate queries, "
          f"{b.counts.queries} paired queries")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with Python assertions enabled")
    limits()
    boundaries()
    popularity()
    larger()
    exhaustive()
    iid_demo()
