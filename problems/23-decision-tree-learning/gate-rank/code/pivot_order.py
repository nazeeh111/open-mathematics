"""Ordinary trees from a fixed order of the indices on an increasing cube.

For tiny truth tables the comparison routines admit both leaf labels at every
node and any stopping choice. A path calculation uses membership access only.
"""
from functools import cache
from itertools import permutations

from trees import bits, demand, summary, unfold


def decisive(ask, ones, order):
    """Find the first switch on the virtual rising chain. None on a constant."""
    top = ones | sum(order)
    if ask(ones) == ask(top):
        return None
    lo, hi = 0, len(order)
    base = ones
    while hi > lo+1:
        mid = (lo+hi)//2
        y = base | sum(order[lo:mid])
        if ask(y):
            hi = mid
        else:
            lo, base = mid, y
    return order[lo]


def walk(ask, word, order, limit=None):
    """Yield records (tested singleton, rising word just before it, actual bit)."""
    free = tuple(order)
    ones = 0
    for _ in range(len(free) if limit is None else min(limit, len(free))):
        i = decisive(ask, ones, free)
        if i is None:
            break
        before = ones | sum(free[:free.index(i)])
        actual = bool(word & i)
        yield i, before, int(actual)
        if actual:
            ones |= i
        free = tuple(j for j in free if j != i)


def truth(n, ask):
    return sum(int(ask(x)) << x for x in range(1 << n))


def permute(table, order):
    # Bit 0 in the new word is the first name in the given order.
    images = [0]
    for i in order:
        images += [x | i for x in images]
    return sum(((table >> x) & 1) << j for j, x in enumerate(images))


@cache
def split(n, f, coord):
    """Variable coord is indexed 0 through n-1 in the current order."""
    size = 1 << coord
    mask = (1 << size)-1
    return tuple(sum(((f >> (2*t+b)*size) & mask) << (t*size)
                     for t in range(1 << (n-1-coord))) for b in (0, 1))


def roots(n, f, policy):
    for j in range(n):
        if policy == 'pivot':
            # Check at the position where the (j+1)st initial bit has risen.
            if (f >> ((1 << (j+1))-1)) & 1:
                yield j
                return
        elif policy == 'ordered':
            left, right = split(n, f, j)
            if left != right:
                yield j
                return
        else:
            demand(policy == 'free', 'unknown policy')
            yield j


@cache
def frontier(n, f, policy):
    """Nondominated (errors, leaves) from every legal stopping tree."""
    volume = 1 << n
    stop = min(f.bit_count(), volume-f.bit_count())
    if not stop:
        return ((0, 1),)
    best = {stop:1}
    for j in roots(n, f, policy):
        a, b = split(n, f, j)
        if a == b:
            continue
        for e, l in frontier(n-1, a, policy):
            for d, r in frontier(n-1, b, policy):
                if e+d < stop:
                    best[e+d] = min(l+r, best.get(e+d, volume+1))
    least = volume+1
    kept = []
    for e, l in sorted(best.items()):
        if l < least:
            kept.append((e, l))
            least = l
    return tuple(kept)


def optimum(n, f, policy, errors):
    return min(l for e, l in frontier(n, f, policy) if e <= errors)


def best_order(n, f, errors, policy='pivot'):
    return min((optimum(n, permute(f, p), policy, errors), p)
               for p in permutations(bits((1 << n)-1)))


def output(table, order, errors=0, policy='pivot'):
    """Minimize leaves, then wrong words. Keep original variable names."""
    order = tuple(order)
    n = len(order)
    demand(0 <= errors <= 1 << n, 'invalid bound')

    def step(state):
        f, names, allowed = state
        m = len(names)
        target = optimum(m, f, policy, allowed)
        if target == 1:
            return int(2*f.bit_count() > (1 << m))
        # Among equally small trees keep the least error, including when
        # the remaining allowance lies on a plateau of the size curve.
        needed = next(e for e, l in frontier(m, f, policy) if l == target)
        for j in roots(m, f, policy):
            a, b = split(m, f, j)
            rest = names[:j]+names[j+1:]
            if a != b:
                for e, l in frontier(m-1, a, policy):
                    for d, r in frontier(m-1, b, policy):
                        if e+d == needed and l+r == target:
                            return names[j], (a, rest, e), (b, rest, d)
        raise ValueError('no attaining branch')

    initial = permute(table, order)
    tree = unfold((initial, order, errors), step)
    demand(summary(tree)[0] == optimum(n, initial, policy, errors), 'wrong size')
    return tree
