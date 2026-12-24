"""End-to-end tests on hidden monotone families, raw projections and rare inputs."""
from fractions import Fraction
from json import dumps
from itertools import combinations

from compiler import Plan, depth_bound, learn
from modules import Op
import pairs
from trees import demand, leaves, summary, predict


def emit(**data):
    print(dumps(data, sort_keys=True), flush=True)


def api():
    unused = Op((False, Op((2, 4), 14), Op((8, 16), 14)), 128)
    cases = [
        (Op((1, 2), 10), 2, lambda x: x & 1),
        (Op((1, 2, 4), 238), 3, lambda x: bool(x & 3)),
        (Op((1, unused), 14), 5, lambda x: x & 1),
        (Op((1, True), 14), 1, lambda _: 1),
        (Op((False, 1), 8), 1, lambda _: 0),
    ]
    for root, n, expected in cases:
        tree = Plan(root, n, n).write()
        summary(tree)
        demand(all(predict(tree, x) == expected(x) for x in range(1 << n)), 'raw projections')
    stats = {}
    t = learn(2, 3, .25, lambda x: x == 3, stats=stats)
    demand(stats['width'] == 2 and all(predict(t, x) == (x == 3) for x in range(4)), 'stats')
    for invalid in [Op((1, 1), 8), Op((1, 2), 6), Op((1, 4), 8)]:
        try:
            Plan(invalid, 2, 2)
        except ValueError:
            continue
        raise ValueError('invalid input should have been rejected')
    emit(case='api', reduced=len(cases), rejected=3, stats=stats)


def rare():
    # x2 AND Maj(x0, x1, AND of the other 257 bits).
    # The two mixed settings of x0,x1 each cost 258 leaves, plus 3 forced exits.
    n, s = 260, 519
    line = [1 << j for j in range(3, n)]
    while len(line) > 1:
        nxt = [Op((a, b), 8) for a, b in zip(line[::2], line[1::2])]
        line = nxt + (line[-1:] if len(line) % 2 else [])
    root = Op((4, Op((1, 2, line[0]), 232)), 8)
    d = depth_bound(n, s, Fraction(1, 4))
    plan = Plan(root, n, d)
    t = plan.write()
    count, depth = summary(t)
    # Exact integer model counts on every leaf. The tail is true on at most
    # one completion once the three short coordinates are specified.
    errors = total = truncated = 0
    for fixed, ones, label in leaves(t):
        truncated += int(fixed.bit_count() == d)
        completions = 1 << (n-3-(fixed >> 3).bit_count())
        tail_possible = int((fixed >> 3) == (ones >> 3))
        for u in range(8):
            if u & fixed != ones & 7:
                continue
            k = (u & 3).bit_count()
            yes = 0 if not u & 4 or not k else (completions if k == 2 else tail_possible)
            errors += completions-yes if label else yes
            total += completions
    demand(total == 1 << n and errors == 2 and truncated and depth == d < n, 'rare mass')
    emit(case='rare', n=n, size=s, depth=depth, rank=plan.rank, states=len(plan.cache),
         expanded=count, at_limit=truncated, error=str(Fraction(errors, total)))


def ramp(m):
    # The only nontrivial group is the whole set, even though a y-first
    # tree has just two lists of m+1 leaves. Check the two-bit witnesses too.
    full = (1 << m)-1
    def target(x):
        return (x & full == full) or bool(x >> m and x & full)
    for i, j in combinations([1 << a for a in range(m)], 2):
        off = full ^ i ^ j
        for anchor, v in [(off, [0, 0, 0, 1]), (1 << m, [0, 1, 1, 1])]:
            demand([target(anchor | mask) for mask in (0, i, j, i|j)] == v, 'pair witness')
    stats = {}
    t = learn(m+1, 2*(m+1), .25, target, stats=stats)
    demand(stats['width'] == m+1, 'minimal fan-in')
    a = pairs.learn(m+1, 2*(m+1), .25, target)
    demand(all(predict(t, x) == predict(a, x) == target(x)
               for x in range(2 << m)), 'large gate')
    emit(case='ramp', data=m, gate=summary(t), width=stats['width'], pair_tree=summary(a))


def address(a):
    # On the middle slice the data block is chosen by the address. Outside
    # that slice a threshold is forced. None of the input groups is supplied.
    slots = [m for m in range(1 << a) if m.bit_count() == a//2]
    n = a + 3*len(slots)
    def target(x):
        z = x & ((1 << a)-1)
        if z in slots:
            return (x >> (a+3*slots.index(z)) & 7).bit_count() >= 2
        return z.bit_count() > a//2
    s = (1 << a) + 5*len(slots)
    calls = 0
    def ask(x):
        nonlocal calls
        calls += 1
        return target(x)
    stats = {}
    t = learn(n, s, .25, ask, stats=stats)
    counts = summary(t)
    demand(stats['width'] <= max(3, a+len(slots)), 'address arity')
    # Equality on both corners of every leaf proves equality throughout.
    for fixed, ones, label in leaves(t):
        demand(target(ones) == target(ones | (((1 << n)-1) ^ fixed)) == label, 'address leaf')
    emit(case='address', n=n, size=s, width=stats['width'], expanded=counts, queries=calls)


if __name__ == '__main__':
    api()
    rare()
    for m in (3, 4, 5, 6, 7):
        ramp(m)
    for a in (2, 3, 4):
        address(a)
