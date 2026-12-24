"""Independent checks for the symmetry-class learner and the counted expansion."""
from fractions import Fraction
from itertools import combinations, product
from json import dumps
from math import comb

from compiler import depth_bound
from learner import ClassPlan, learn
from modules import Op, evaluate, group
from orbits import OrbitGate, recover, uncovered
from trees import bits, demand, leaves, predict, summary
from verify_gates import direct_primes, rank
from verify_ranks import cost


def emit(**row):
    print(dumps(row, sort_keys=True), flush=True)


def grid():
    # Each class has three entries. Try all partial families of pattern
    # primes obtained from several monotone cuts of the three-count grid.
    groups = (7, 56, 448)
    box = list(product(range(4), repeat=3))
    rows = {a: [] for a in box}
    for x in range(512):
        rows[tuple((x & g).bit_count() for g in groups)].append(x)
    tests = deep = complete = 0
    for w in [(1, 1, 1), (1, 2, 4), (1, 3, 3)]:
        def score(x):
            return sum(i*j for i, j in zip(x, w))
        for k in range(1, 3*sum(w)+1):
            lo = [x for x in box if score(x) >= k and
                  all(not a or score(x)-b < k for a, b in zip(x, w))]
            hi = [x for x in box if score(x) < k and
                  all(a == 3 or score(x)+b >= k for a, b in zip(x, w))]
            patterns = [(1, x) for x in lo] + [(0, x) for x in hi]
            for r in (0, 1, 2):
                for omit in combinations(range(len(patterns)), r):
                    saved = [(b, x) for i, (b, x) in enumerate(patterns) if i not in omit]
                    pos = [z for b, x in saved if b for z in rows[x]]
                    neg = [511 ^ z for b, x in saved if not b for z in rows[x]]
                    size = max([1]+[len(rows[x]) for _, x in saved])
                    y = uncovered(groups, pos, neg, size)
                    demand((y is None) == (r == 0), 'grid coverage')
                    tests += 1
                    if y is None:
                        complete += 1
                        continue
                    coord = tuple((y & g).bit_count() for g in groups)
                    demand(not any(all(i <= j for i, j in zip(x, coord)) if b
                                   else all(i >= j for i, j in zip(x, coord))
                                   for b, x in saved), 'spurious gap')
                    j = sum(0 < a < 3 for a in coord)
                    demand(3**j <= 3*size**2, 'interior budget')
                    deep += j == 3
    emit(case='grid', tests=tests, complete=complete, all_interior=deep)


def seed():
    n = 10
    flags = [1] + [1 << j for j in range(2, n)] + [2]

    def target(x):
        for j, i in enumerate(flags[:-1]):
            if bool(x & i) == bool(j % 2):
                return j % 2
        return int(bool(x & flags[-1]))
    v = tuple(target(x) for x in range(1 << n))
    p, q = direct_primes(v, 1), direct_primes(v, 0)
    rows = [(x, 1) for x in sorted(p)] + [(x ^ ((1 << n)-1), 0) for x in sorted(q)]
    demand(len(rows) == n+1, 'list budget')
    whole = recover(n, n+1, n, target)
    demand(len(whole.groups) == n-1, 'unexpected whole-list symmetry')
    stats = {}
    slots, gate, _, _ = group((1 << n)-1, 0, rows, n, target, stats, None, (1, n+1))
    demand(set(slots) == set(flags[-2:]) and len(gate.groups) == 1, 'failed seed recovery')
    t = learn(n, n+1, Fraction(1, 8), target, max_classes=1)
    demand(all(y == predict(t, x) for x, y in enumerate(v)), 'list output')
    emit(case='failed_seed', n=n, first_class_count=len(whole.groups),
         accepted_slots=slots, stats=stats, tree=summary(t))


def two_groups(m):
    n = 2*m
    A = (1 << m)-1
    def target(x):
        return int(x.bit_count() >= 3 or (x & A and x >> m != 0))
    bound = sum(comb(n, k) for k in range(4))
    direct = recover(n, bound, 2, target)
    demand(direct.groups == (A, A << m), 'wrong classes')

    # A pool of either color cannot form a separate gate. Check every
    # possible nonsingleton, proper module in the smaller cases.
    ruled_out = 0
    if n <= 10:
        full = (1 << n)-1
        for g in range(1, full):
            if g.bit_count() == 1:
                continue
            active = set()
            outside = [0, *bits(g ^ full)]
            for z in outside:
                if target(z) != target(z | g):
                    active.add(tuple(target(z | x) for x in [0, *bits(g)]))
            # For an isolated same-color pair, one-hot assignments in
            # the two colors expose its AND and OR sections.
            demand(len(active) >= 2, 'undetected module')
            ruled_out += 1
    stats = {}
    calls = 0
    def ask(x):
        nonlocal calls
        calls += 1
        return target(x)
    tree = learn(n, bound, Fraction(1, 4), ask, stats=stats)
    demand(stats['classes'] == 2, 'class budget')
    for fixed, ones, label in leaves(tree):
        demand(target(ones) == label == target(ones | (((1 << n)-1) ^ fixed)), 'two classes')
    emit(case='two_groups', n=n, rejected_modules=ruled_out, stats=stats,
         calls=calls, tree=summary(tree), upper=bound)


def threshold(children, k):
    children = tuple(children)
    m = len(children)
    slots = tuple(bits((1 << m)-1))
    def subsets(a):
        return tuple(sum(v) for v in combinations(slots, a))
    return Op(children, OrbitGate(subsets(k), subsets(m-k+1), ((1 << m)-1,)))


def mixed():
    # The first two lists in each formula start with the same sign and
    # have different numbers of runs. Check against *all* raw first moves.
    trials = 0
    for stop, t in product((0, 1), range(1, 5)):
        n = 9
        k = 2-stop
        a = threshold((1, 2), k)
        b = threshold((4, threshold((8, threshold((16, 32), k)), 3-k)), k)
        c = threshold((64, 128), 3-k)
        root = threshold((a, b, c, 256), t)
        plan = ClassPlan(root, n, n)
        tree = plan.write()
        truth = tuple(evaluate(root, x) for x in range(1 << n))
        demand(all(predict(tree, x) == y for x, y in enumerate(truth)), 'run semantics')
        demand(cost(truth, 0, 0) == rank(tree) == plan.rank, 'run minimax')
        trials += 1
    emit(case='mixed_lists', trials=trials, n=n)


def rare():
    n, s = 260, 519
    line = threshold((1 << j for j in range(3, n)), n-3)
    root = threshold((4, threshold((1, 2, line), 2)), 2)
    d = depth_bound(n, s, Fraction(1, 4))
    plan = ClassPlan(root, n, d)
    tree = plan.write()
    count, depth = summary(tree)
    errors = total = at_limit = 0
    for fixed, ones, label in leaves(tree):
        at_limit += fixed.bit_count() == d
        free = 1 << (n-3-(fixed >> 3).bit_count())
        tail_possible = int((fixed >> 3) == (ones >> 3))
        for u in range(8):
            if u & fixed != ones & 7:
                continue
            k = (u & 3).bit_count()
            yes = 0 if not u & 4 or not k else (free if k == 2 else tail_possible)
            errors += free-yes if label else yes
            total += free
    demand(total == 1 << n and errors == 2 and at_limit and depth == d < n, 'rare mass')
    emit(case='rare', n=n, size=s, depth=depth, rank_bound=plan.rank, states=len(plan.cache),
         expanded=count, at_limit=at_limit, error=str(Fraction(errors, total)))


if __name__ == '__main__':
    seed()
    mixed()
    rare()
    for m in (3, 4, 5, 6):
        two_groups(m)
    grid()
