"""Force real plan expansion after forgetting old responses."""
from collections import Counter
from fractions import Fraction
from itertools import permutations
import json

from learner import bits, demand, direct, learn, lists, plan, residual, scale, union
from controls_test import primes
from census import tables
from trees import predict, summary
import restarts


def majority(a, b, c):
    return tuple(sorted((a | b, b | c, c | a)))


def driver(n, start=0, stop=None):
    """Use a three-bit majority at each possible noncontrol data position."""
    stats = Counter()
    first = None
    full = (1 << n)-1
    spare, last = 1 << n, 2 << n
    for t in tables(n)[start:stop]:
        pair = primes(n, t)
        if union(pair[1]) != full:
            continue
        for j in bits(full):
            block = j | spare | last
            big = plan((majority(j, spare, last),)*2, block, n+2, 1000, Counter())
            demand(big.fee == 2, 'unusual majority')
            parts = tuple(i if i != j else block for i in bits(full))
            children = [direct(((i,None),)) if i != block else big for i in parts]
            for control in bits(full ^ j):
                log = Counter()
                h = restarts.schedule(pair, parts, children, control, n+2, 8,
                                      log, residual, union)
                demand(h and h.fee <= n+2, 'lost plan')
                raw = full | spare | last
                y = restarts.write(h, raw, n+2, log)
                count, depth = summary(y)
                demand(depth <= n+2 and count == log['leaves'], 'reported size')
                for x in range(1 << (n+2)):
                    proj = (x & full & ~j) | (j if (x & block).bit_count() >= 2 else 0)
                    demand(predict(y,x) == (t >> proj) & 1, 'wrong after a deletion')
                stats['trees'] += 1
                stats['words'] += 1 << (n+2)
                for key in ('certified_jumps', 'replayed', 'reset_states', 'leaves'):
                    stats[key] += log[key]
                if log['replayed']:
                    stats['using_replay'] += 1
                    if first is None:
                        first = dict(table=t, control=control, heavy=j, fee=h.fee, **log)
    return dict(n=n, first=first, **stats)


def masks():
    # Consider the complete graph on four lights plus one heavy slot.
    # Four controls pick among the six unordered pairs at middle addresses.
    cells = {x: 16 | (x >> 5) if x.bit_count() == 2 else 0
             for x in range(0, 16 << 5, 32)}
    groups = restarts.cover_masks(cells, 15 << 5, [0, 16], 5)
    demand(15 in groups and max(map(int.bit_count, groups)) == 4, 'lost matching')
    demand(15 not in restarts.cover_masks(cells, 15 << 5, [0,16], 3), 'ignoring cap')
    return sorted(groups)


def selector():
    # Six ordered pairs on three light inputs can all hide the majority block.
    pairs = list(permutations((16, 32, 64), 2))
    which = dict(zip((u for u in range(16) if u.bit_count() == 2), pairs))

    def label(x):
        a = x & 15
        if a not in which:
            return int(a.bit_count() > 2)
        i,j = which[a]
        return int(bool(x & i) and (bool(x & j) or (x >> 7).bit_count() >= 2))

    calls = set()
    def ask(x):
        demand(x not in calls and 0 <= x < 1024, 'membership')
        calls.add(x)
        return label(x)

    # Four control tests, then at most eight leaves at each of six addresses.
    y, log = learn(10, 58, Fraction(1, 32), ask, order=3, resets=True, density=1)
    demand(log['queries'] == len(calls), 'query accounting')
    demand(not sum(label(x) != predict(y, x) for x in range(1024)), 'hidden selector')
    demand(log.get('replayed', 0) > 0, 'selector never replayed a raw answer')
    demand(log['reset_states'] and log['matching_max'] and log['certified_jumps'],
           'search did not reach a matching')
    return log


def retained():
    """A continuing chain is present during a legal deletion."""
    # c is an AND on bits 1,16,32. The other logical formula is
    # a AND (b OR majority). Thus c=unsettled and a=0 allows a jump.
    c = direct(((1,0), (16,0), (32,None)))
    g = 8 | 64 | 128
    big = plan((majority(8,64,128),)*2, g, 8, 100, Counter())
    parts = (49, 2, 4, g)
    children = [c, direct(((2,None),)), direct(((4,None),)), big]

    def f(x):
        return int(bool(x & 1 or (x & 2 and x & 12)))
    t = sum(f(x) << x for x in range(16))
    pair = primes(4, t)
    runs = []
    for d in (2,3,4,8):
        log = Counter()
        h = restarts.schedule(pair, parts, children, 1, d, 8, log, residual, union)
        demand(h and bool(log['charged_prefixes']) == (d >= 3), 'untested retained state')
        y = restarts.write(h, 255, d, log)
        demand(log['depth'] <= d, 'horizon')
        if d == 8:
            for x in range(256):
                p = (x & 6) | int(x & 49 == 49) | (8 if (x & g).bit_count() >= 2 else 0)
                demand(f(p) == predict(y, x), 'retained-prefix execution')
        runs.append(dict(horizon=d, fee=h.fee, **log))
    demand(restarts.remaining(6,(2,-1,3,-2,0)) == 1, 'prefix debit')
    return runs


def cached():
    """A selected restart reuses an answer on which the output depends."""
    from itertools import combinations
    from slot_search import Action, Plan

    # Logical sections on c,d, in order 00,01,10,11:
    # zero, H, Y AND (G OR X), one. The three blocks are majorities.
    block_y, block_g, block_h = 7, 127 << 3, 31 << 10
    y, g, h, x, c, d = 1, 8, 1024, 32768, 65536, 131072
    parts = block_y, block_g, block_h, x, c, d
    children = []
    for block, fee in zip(parts[:3], (2,4,3)):
        rows = tuple(sorted(map(sum, combinations(bits(block), fee))))
        child = plan((rows,rows), block, 18, 100, Counter())
        demand(child.fee == fee, 'wrong majority fee')
        children.append(child)
    children.extend(direct(((i,None),)) for i in (x,c,d))
    pair = lists(((c|d, d|y, d|g|x, c|h), (c|d, d|h, c|y|g, c|y|x)))
    stats = Counter()
    choice = restarts.schedule(pair, parts, children, c|d, 18, 9, stats, residual, union)
    demand(choice and choice.fee == 6 and choice.root.source is children[0],
           'did not select the Y-first plan')
    tree = restarts.write(choice, (1 << 18)-1, 18, stats)
    demand(stats['cached_calls'] > 0, 'selected plan never reused Y')
    for z in range(1 << 18):
        if z & c:
            yes = bool(z & d) or ((z & block_y).bit_count() >= 2 and
                                  (bool(z & x) or (z & block_g).bit_count() >= 4))
        else:
            yes = bool(z & d) and (z & block_h).bit_count() >= 3
        demand(predict(tree, z) == int(yes), 'wrong answer after a cached call')
    stats.update(words=1 << 18, fee=choice.fee)
    # If all bits have been read, an unresolved stop uses the list.
    stop = Plan(Action(1,0,None,None),1)
    last = restarts.write(stop, 1, 1, Counter(), complete=lambda x: x & 1)
    demand([predict(last,x) for x in (0,1)] == [0,1], 'full-depth rule')
    return dict(stats)


def expensive():
    """Three logical data slots are themselves independent majorities."""
    # c OR (a AND (b OR g)) permits deleting a first heavy slot g
    # after a settles to zero. All three child plans have equal fees.
    blocks = (7,56,448)
    parts = blocks+(512,)
    stats = Counter()
    children = []
    for block in blocks:
        row = majority(*bits(block))
        children.append(plan((row, row), block, 10, 100, Counter()))
    children.append(direct(((512,None),)))
    # g,a,b,c represented by the least set bits of their raw blocks.
    pair = lists(((512|8, 512|1|64), (512,8|1,8|64)))
    h = restarts.schedule(pair, parts, children, 512, 10, 8, stats, residual, union)
    demand(h and stats['partner_max'] == 2 and stats['forgotten_calls'] > 0,
           'no nonchain reset among the explored transitions')
    y = restarts.write(h, 1023, 10, stats)
    for x in range(1024):
        g, a, b = ((x & z).bit_count() >= 2 for z in blocks)
        demand(predict(y, x) == int(bool(x & 512) or a and (b or g)), 'heavy reset')
    demand(scale(3,benchmark=36) == 102536 and scale(3,benchmark=10000) > 102536,
           'scale did not include the optional partner budget')
    return dict(stats)


if __name__ == '__main__':
    data = [driver(n) for n in (3,4)]
    demand(sum(a['using_replay'] for a in data if 'using_replay' in a), 'no replay')
    print(json.dumps(dict(census=data, masks=masks(), selector=selector(),
                          retained=retained(), cached=cached(), expensive=expensive()),
                     sort_keys=True, indent=2))
