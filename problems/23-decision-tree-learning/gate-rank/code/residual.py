"""Collect jointly necessary test sets and fit a tree to residual functions.

No graph, polynomial or comparison tree as input. The randomized mode uses
averages of exact optimizations on small tables. Deterministic mode uses
conditional Fourier coefficients. The assembly uses a shortest-tree recurrence
with an unconditional disagreement cost on each edge. See the accompanying
paper for the representation hypotheses and the connection to Wang's Lemma I.1.
"""
from collections import Counter
from fractions import Fraction
from functools import cache
from math import ceil
from random import Random, SystemRandom

from flat import ensemble
from shadow import subsets, unions
from trees import Node, bits, ceil_log, demand, predict, summary, unfold


def bias_words(n, tolerance):
    """A common multiset of full inputs with parity bias below tolerance."""
    m = max(1, ceil_log(2*max(1, n)/tolerance))
    return tuple(range(1 << n)) if 2*m >= n else tuple(ensemble(n, m))


def forced_leaves(labels):
    """Fewest full-depth leaves of an exact tree on a table (in binary order)."""
    @cache
    def score(t):
        if len(t) == 1:
            return 1
        if min(t) == max(t):
            return 0
        best = len(t)
        for i in bits(len(t)-1):
            a = tuple(y for x, y in enumerate(t) if not x & i)
            b = tuple(y for x, y in enumerate(t) if x & i)
            best = min(best, score(a)+score(b))
            if not best:
                break
        return best
    return score(tuple(labels))


def weight(mask, words, ask, fourier):
    """Average over fresh exteriors. Every corner on mask is queried."""
    cube = tuple(reversed(list(subsets(mask))))
    order = len(cube)
    total = 0
    for z, mult in Counter(x & ~mask for x in words).items():
        t = tuple(int(ask(z | u)) for u in cube)
        if fourier:
            value = sum((2*b-1)*(-1)**(j.bit_count()) for j, b in enumerate(t))
            total += mult*value*value
        else:
            total += mult*forced_leaves(t)
    return Fraction(total, len(words)*order*(order if fourier else 1))


def collect(n, size, tau, ask, *, fourier=False, seed=None, stats=None):
    """Return a downward closure. A random overflow is signaled by None.

    Passing a seed selects a reproducible test, not a success guarantee for
    that seed. The oracle is fixed independently of the uniform samples.
    """
    tau = Fraction(tau)
    demand(n >= 0 and size >= 1 and 0 < tau <= 1, 'invalid collection parameters')
    if fourier:
        words = bias_words(n, tau/(4*size**2))
    else:
        # Hoeffding with t=tau/4 and 2^n possible sets, failure at most 1/6.
        count = ceil(8*(n+4)/tau**2)
        if 1 << n <= count:
            words = tuple(range(1 << n))
        else:
            rng = SystemRandom() if seed is None else Random(seed)
            words = tuple(rng.getrandbits(n) for _ in range(count))
    return explore(n, size, tau, lambda m: weight(m, words, ask, fourier), len(words), stats)


def explore(n, size, tau, score, batch, stats=None):
    """Downward search with both width and number of acceptances capped."""
    full = (1 << n)-1
    cap = int(2*size/tau)
    depth = min(n, int(size/tau).bit_length()-1)
    tested = {0}
    accepted = {0}
    fringe = [0]
    while fringe:
        t = fringe.pop()
        if t.bit_count() >= depth:
            continue
        for i in bits(full ^ t):
            m = t | i
            if m in tested:
                continue
            tested.add(m)
            if score(m) >= 3*tau/4:
                accepted.add(m)
                if len(accepted) > cap:
                    return None
                fringe.append(m)
    # Sampling may make a retained set have a submask below the cutoff.
    pool = frozenset(q for m in accepted for q in subsets(m))
    if stats is not None:
        stats.update(batch=batch, tests=len(tested), kept=len(accepted),
                     closure=len(pool), mask_depth=depth)
    return pool


def _without(t, i, b):
    """Select a single value for every later occurrence of i in this copy."""
    # Every child has already been made fresh. Only one occurrence
    # can be met along a path. Use new occurrences in both options.
    def step(u):
        if isinstance(u, Node) and u.bit == i:
            u = u.high if b else u.low
        if isinstance(u, Node):
            return u.bit, (u.low,), (u.high,)
        return u
    return unfold((t,), lambda state: step(state[0]))


def _code(labels):
    return sum(int(y) << j for j, y in enumerate(labels))


def assemble(n, size, depth, ask, masks, words, *, stats=None):
    """Minimum empirical edge cost, then expand and remove repeated tests.

    Distinct restrictions with identical measured corner profiles are
    interchangeable for this optimization. A profile has 1+2n bit vectors.
    Depth and size are upper bounds. Costs are integers scaled by the input
    batch length and two to the remaining depth.
    """
    demand(n >= 0 and size >= 1 and depth >= 0 and words, 'invalid fit parameters')
    flags = tuple(bits((1 << n)-1))
    mass = len(words)
    all_true = (1 << mass)-1

    def profile(m, o):
        def labels(k, v):
            return _code(ask((x & ~k) | v) for x in words)
        cols = [labels(m, o)]
        for i in flags:
            if m & i:
                cols.extend((cols[0], cols[0]))
            else:
                cols.extend((labels(m | i, o), labels(m | i, o | i)))
        return tuple(cols)

    root = profile(0, 0)
    profiles = {root}
    for m in masks:
        for o in subsets(m):
            profiles.add(profile(m, o))
    for k in (0, all_true):
        profiles.add((k,)*(1+2*n))
    rows = [root]+sorted(profiles-{root})
    num = len(rows)
    # A row is represented by an index. A column fixes one proposed test bit.
    edges = {v: tuple((v ^ row[0]).bit_count() for row in rows)
             for v in {val for row in rows for val in row[1:]}}
    stop = [(min(a, mass-a), int(2*a > mass)) for a in
            (r[0].bit_count() for r in rows)]
    plans = {}
    # At depth j-1 there is no need for more than 2^(j-1) leaves.
    previous = [[0, cost] for cost, b in stop]
    for j in range(1, depth+1):
        old_cap = len(previous[0])-1
        cap = min(size, 1 << j)
        incoming = {}
        for v, prices in edges.items():
            incoming[v] = [None]+[min(((prices[h] << (j-1))+previous[h][a], h)
                                     for h in range(num)) for a in range(1, old_cap+1)]
        layer = []
        for u, row in enumerate(rows):
            base, _ = stop[u]
            costs = [0]+[base << j]*cap
            for budget in range(2, cap+1):
                if not costs[budget]:
                    continue
                for z, i in enumerate(flags):
                    left = incoming[row[1+2*z]]
                    right = incoming[row[2+2*z]]
                    for a in range(max(1, budget-old_cap), min(old_cap, budget-1)+1):
                        b = budget-a
                        low, g = left[a]
                        high, h = right[b]
                        if low+high < costs[budget]:
                            costs[budget] = low+high
                            plans[j, u, budget] = (i, z, (g, a), (h, b))
            layer.append(costs)
        previous = layer

    limit = min(size, 1 << depth)
    used = 0
    rebound = 0
    todo = [(depth, 0, limit, False)]
    done = []
    while todo:
        j, u, budget, seen = todo.pop()
        plan = plans.get((j, u, budget))
        if plan is None:
            used += 1
            done.append(stop[u][1])
            continue
        i, z, low, high = plan
        if not seen:
            todo.extend(((j, u, budget, True), (j-1, *high, False), (j-1, *low, False)))
            continue
        right = done.pop()
        left = done.pop()
        children = []
        for b, child in enumerate((left, right)):
            target = rows[u][1+2*z+b]

            def loss(t):
                return (_code(predict(t, x) for x in words) ^ target).bit_count()

            options = [_without(child, i, c) for c in (0, 1)]
            choice = min((b, 1-b), key=lambda c: loss(options[c]))
            rebound += int(choice != b)
            children.append(options[choice])
        done.append(Node(i, *children))

    demand(len(done) == 1, 'bad expansion stack')
    t = done[0]
    count, height = summary(t)
    demand(count <= used <= size and height <= depth, 'plan expansion')
    if stats is not None:
        stats.update(rows=num, anchors=mass, written=count, expanded=used, depth=height,
                     rebound=rebound, edge_cost=str(Fraction(previous[0][limit], mass << depth)))
    return t


def learn(n, size, epsilon, ask, tau, count=1, *, fourier=False, seed=None, stats=None):
    """Bounded trial. Return an s-leaf tree or None after explicit validation.

    Success is guaranteed under the stated residual approximation promise
    (probability at least 5/6 in random mode with fresh independent bits).
    """
    eps = Fraction(epsilon)
    demand(n >= 0 and size >= 1 and 0 < eps < 1 and count >= 1, 'invalid parameters')
    query = cache(ask)
    pool = collect(n, size, tau, query, fourier=fourier, seed=seed, stats=stats)
    return finish(n, size, eps, query, pool, count, stats)


def finish(n, size, eps, query, pool, count, stats=None):
    """Assemble on the original cube and require a deterministic error check."""
    if pool is None:
        return None
    masks = unions(pool, count)
    depth = min(n, ceil_log(4*size/eps))
    gamma = eps/(32*(depth+1))
    words = bias_words(n, gamma/size**2)
    tree = assemble(n, size, depth, query, masks, words, stats=stats)
    loss = Fraction(sum(query(x) != predict(tree, x) for x in words), len(words))
    if stats is not None:
        stats.update(queries=query.cache_info().misses, masks=len(masks), loss=str(loss))
    return tree if loss+gamma <= eps else None
