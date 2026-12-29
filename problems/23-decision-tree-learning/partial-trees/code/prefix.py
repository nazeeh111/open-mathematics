"""Learn with an unknown schedule of simultaneous high-influence tests.

A prefix of the current ranking can be read before recalculating influences.
Every terminal is a rank search, using conditional versions of the statistics.
"""
from collections import Counter
from fractions import Fraction
from math import ceil
from statistics import median_low

from batch import batch, lift, observe, statistics
from by_rank import Limits, describe, from_table, predict, training
from sampling import check, log_up, positions
from pruning import terminal


def conditional_from_examples(joint):
    """Conditional on pins of mass 2^-d. The empirical denominator stays fixed."""
    def view(fixed, ones):
        scale = 1 << fixed.bit_count()

        def mass(p, x, b):
            check(not fixed & p, 'pin overlap')
            return scale*joint(fixed | p, ones | x, b)

        def influence(i):
            if fixed & i:
                return Fraction(0)
            return abs(mass(i, i, True)+mass(i, 0, False)
                       - mass(i, i, False)-mass(i, 0, True))

        return influence, mass
    return view


def conditional_from_queries(tables):
    _, joint = statistics(tables)

    def view(fixed, ones):
        scale = 1 << fixed.bit_count()

        def mass(p, x, b):
            check(not fixed & p, 'pin overlap')
            return scale*joint(fixed | p, ones | x, b)

        def influence(i):
            if i & fixed:
                return Fraction(0)
            estimates = []
            j = i.bit_length()-1
            for h, freq, labels in tables:
                change = 1 << h[j]
                hits = sum(m for y, m in freq.items() if labels[y] != labels[y ^ change]
                           and lift(y, h) & fixed == ones)
                estimates.append(Fraction(scale*hits, sum(freq.values())))
            return median_low(estimates)

        return influence, mass
    return view


def search(limits, budget, view, *, longest=None, prune=False):
    """Try every length. A finite value of longest restricts the rule for tests."""
    full = (1 << limits.n)-1
    log = Counter()

    def visit(fixed, ones, left):
        log['faces'] += 1
        inf, mass = view(fixed, ones)
        scores = {i: inf(i) for i in positions(full)}
        if prune:
            result = terminal(limits, view, fixed, ones, log)
        else:
            result, stats = from_table(limits, scores.__getitem__, mass)
            log['rank_calls'] += stats.get('calls', 0)
        if result is not None:
            return result
        remaining = sorted(positions(full ^ fixed), key=lambda i: (-scores[i], i))
        stop = min(len(remaining), left)
        if longest is not None:
            stop = min(stop, longest)
        mask = 0
        for q in range(1, stop+1):
            mask |= remaining[q-1]
            children = []
            for word in range(1 << q):
                pins = sum(remaining[j] for j in range(q) if word >> j & 1)
                subtree = yield visit(fixed | mask, ones | pins, left-q)
                if subtree is None:
                    log['rejected_batches'] += 1
                    break
                children.append(subtree)
            else:
                # Low-to-high word order pairs adjacent words on remaining[0].
                for i in remaining[:q]:
                    children = [(i, children[k], children[k+1])
                                for k in range(0, len(children), 2)]
                log['largest_batch'] = max(log['largest_batch'], q)
                return children[0]
        return None

    frames = [visit(0, 0, budget)]
    answer = None
    while frames:
        try:
            frames.append(frames[-1].send(answer))
            answer = None
        except StopIteration as end:
            answer = end.value
            frames.pop()
    check(log['faces'] <= 4**budget, 'search count')
    if answer is not None:
        log.update(describe(answer))
        check(log['depth'] <= budget+limits.depth and log['rank'] <= budget+limits.r,
              'large output')
    return answer, dict(log)


def settings(n, rank, budget, eps, margin, *, prune=False):
    check(0 <= budget <= n and 0 < margin <= 1, 'budget or margin')
    local = Limits(n, rank, Fraction(eps))
    # The measurement proof works with the same extra precision if rank+budget>n.
    overall = Limits(n, min(rank+budget, n), min(local.eps, Fraction(margin))
                     / (rank if prune else 1) / (1 << max(0, rank+budget-n)))
    check(overall.depth >= local.depth+3*budget, 'insufficient precision')
    return local, overall


def examples(n, rank, budget, eps, margin, sample, *, trial_size=4096, prune=False):
    """Use fresh uniform examples only. One optional pilot precedes the full bound."""
    rank, budget = min(n, rank), min(n, budget)
    local, overall = settings(n, rank, budget, eps, margin, prune=prune)
    maximum = 2*overall.examples
    check(0 <= trial_size <= maximum, 'training count')
    for count in ([trial_size] if trial_size else []) + [maximum]:
        _, joint = training(n, sample, count)
        tree, log = search(local, budget, conditional_from_examples(joint), prune=prune)
        if count == maximum:
            return (tree if tree is not None else False), dict(
                mode='full' if tree is not None else 'fallback', training=count, **log)
        if tree is not None:
            size = ceil(8/local.eps**2)
            mistakes = sum(predict(tree, x) != b for x, b in (sample() for _ in range(size)))
            if 2*mistakes <= size*local.eps:
                return tree, dict(mode='validated', training=count, validation=size,
                                  mistakes=mistakes, **log)
    raise ValueError('missing full trial')


def queries(n, rank, budget, eps, margin, oracle, *, prune=False):
    """Fixed membership queries. A rank promise is needed only at the leaves."""
    rank, budget = min(n, rank), min(n, budget)
    local, overall = settings(n, rank, budget, eps, margin, prune=prune)
    m = overall.width
    q = 16*(2*m+overall.depth+2)**2
    degree = log_up(q*16*m*m/overall.tau)
    direct = (1 << n) <= (q+1)*(1 << (2*degree))*q*log_up(4*n)
    tables, total = observe(batch(n, q, degree, direct=direct), oracle)
    tree, log = search(local, budget, conditional_from_queries(tables), prune=prune)
    check(tree is not None, 'no strategy found')
    return tree, dict(queries=total, direct=direct, **log)
