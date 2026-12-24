"""Low-rank search after a certificate fails to extend.

All queries are on the original monotone oracle. There is no access to
the comparison tree or its exceptional leaves. The rank search can add
terms and can also discover a short witness for retaining an upper state.
"""
from fractions import Fraction
from functools import cache

from flat import ensemble
from lifted import fit_upper, residual_prime, union_of_primes
from trees import Node, bits, ceil_log, demand, leaves, unfold


class Witness(Exception):
    """Interrupt one search with a membership witness."""


def bump(stats, key):
    if stats is not None:
        stats[key] = stats.get(key, 0) + 1


def rank_fit(terms, label, rank, depth, separate, stats):
    """Ehrenfeucht--Haussler recursion. Only rank-zero failures need witnesses.

    Y contains already favorable positions on the trial path. The tuple of
    active terms is kept in original coordinates, including favorable pins.
    """
    support = 0
    for p in terms:
        support |= p

    def solve(free, y, live, r, h):
        bump(stats, 'searches')
        if not live:
            return 1-label
        if any(not p & ~y for p in live):
            return label
        if not h:
            return 1-label
        if not r:
            if separate(y, live[0]):
                return label
            bump(stats, 'separations')
            return None
        for i in bits(free):
            reduced = tuple(p for p in live if not p & i)
            follow = ((free ^ i, y, reduced), (free ^ i, y | i, live))
            for side in (0, 1):
                first = yield (*follow[side], r-1, h-1)
                if first is None:
                    continue
                # The continuing branch is the restriction of the same
                # rank-r comparator, so there is no need to reconsider i.
                other = yield (*follow[1-side], r, h-1)
                if other is None:
                    return None
                return Node(i, first, other) if side != label else Node(i, other, first)
        return None

    stack = [solve(support, 0, terms, rank, depth)]
    value = None
    while stack:
        try:
            child = stack[-1].send(value)
        except StopIteration as stop:
            stack.pop()
            value = stop.value
        else:
            stack.append(solve(*child))
            value = None
    return value


def search_sign(full, free, ones, b, ask, valid, anchors, D, h, a, r, stats=None):
    """Return a terminal, a short extension, or evidence against the trial."""
    fixed = ones if b else full ^ free ^ ones

    def point(u):
        return ones | (u if b else free ^ u)

    def yes(u):
        return ask(point(u)) == b

    def shrink(u):
        return residual_prime(ask, free, point(u), b)

    def separate(y, p):
        if yes(y):
            # The least favorable completion already has label b.
            # This whole condition is b even if the DNF missed it.
            bump(stats, 'repairs')
            return True
        # A nonconstant pair must disagree in the relabeled comparator,
        # unless a b-support of a possible leaf has the proposed signature.
        z = y | p
        u = z
        while True:
            if valid(b, fixed | u):
                bump(stats, 'subset_hits')
                raise Witness('hit', None)
            if not u:
                break
            u = (u-1) & z
        return False

    known = []
    while True:
        try:
            tree = rank_fit(tuple(known), b, r, h, separate, stats)
            if tree is None:
                return ('blocked',)
            # First try an exact test at the favorable corner of each
            # opposite leaf above the depth cutoff. This avoids an
            # anchor scan when the current terms already suffice.
            uncertain = False
            for used, positive, label in leaves(tree):
                if label == b or (used.bit_count() == h and used != free):
                    continue
                z = free ^ (used ^ positive if b else positive)
                if yes(z):
                    t = shrink(z)
                    if t.bit_count() <= D:
                        raise Witness('term', t)
                    uncertain = True
            if uncertain:
                bump(stats, 'scans')
                for z in anchors(free):
                    if not yes(z) or any(not p & ~z for p in known):
                        continue
                    t = shrink(z)
                    if t.bit_count() <= D:
                        raise Witness('term', t)
            return 'terms', tree
        except Witness as signal:
            kind, t = signal.args
            if kind == 'hit' or valid(b, fixed | t):
                return ('hit',)
            if len(known) >= a:
                return ('blocked',)
            demand(t not in known and t.bit_count() <= max(h, D), 'bad certificate update')
            known.append(t)
            bump(stats, 'added')


def learn(n, size, epsilon, ask, *, order=1, exceptions=0, comparator=None,
          trial_rank=None, stats=None):
    """Return a certified tree or None. No claim of recognizing the class.

    With exceptions=a, a comparator of at most S leaves with at most a
    invalid favorable supports per sign suffices. trial_rank can be used
    to explore a lower rank bound for the relabeled comparison subtrees.
    """
    S = size if comparator is None else comparator
    a = exceptions
    demand(n >= 0 and size >= 1 and S >= 1 and 0 < epsilon < 1, 'invalid parameters')
    demand(order >= 1 and a >= 0, 'invalid structural trial')
    r = (0 if a == 0 else 1+ceil_log(a)) if trial_rank is None else trial_rank
    demand(r >= 0, 'negative rank trial')
    eps = Fraction(epsilon)
    ask = cache(ask)
    full = (1 << n)-1
    d = min(n, ceil_log(8*S/eps))
    D = ceil_log(64*size/eps)
    h = 3*(r+ceil_log(8/eps))
    m = ceil_log(128*max(1, n)*size*(1 << h)/eps)

    @cache
    def valid(b, mask):
        return union_of_primes(full, ask, b, mask, order)

    def anchors(free):
        # Anchors are favorable-coordinate sets. Projection, complementation
        # and removal of duplicates preserve the tests for uncovered points.
        if 2*m >= free.bit_count():
            z = free
            while True:
                yield z
                if not z:
                    break
                z = (z-1) & free
        else:
            for word in ensemble(n, m):
                yield word & free

    if stats is not None:
        stats.update(blocked=0, terminals=0, fallbacks=0, retained=0, expanded=0)

    def examine(free, ones):
        if not free:
            return 'stop', ask(ones)
        if n-free.bit_count() >= d:
            return 'stop', 0
        if ask(ones) == ask(ones | free):
            return 'stop', ask(ones)
        failed = False
        for b in (0, 1):
            answer = search_sign(full, free, ones, b, ask, valid, anchors, D, h, a, r, stats)
            if answer[0] == 'terms':
                return answer
            failed |= answer[0] == 'blocked'
        return ('blocked',) if failed else ('internal',)

    first, value, policy = fit_upper(n, S, examine, stats)
    if stats is not None:
        stats.update(rank=r, bottom=h, cap=d, upper=value if value <= S else None,
                     states=len(policy), queries=ask.cache_info().misses)
    if value > S:
        return None

    def probe(key):
        if len(key) == 2:
            free, ones = key
            action = policy[key][1]
            if action[0] == 'test':
                i = action[1]
                return i, (free ^ i, ones), (free ^ i, ones | i)
            demand(action[0] in ('stop', 'terms'), 'infeasible policy')
            key = action[1]
        else:
            key, = key
        if isinstance(key, Node):
            return key.bit, (key.low,), (key.high,)
        bump(stats, 'expanded')
        return key
    return unfold(first, probe)


def automatic(n, size, epsilon, ask, *, stats=None):
    """Try successively larger leaf-exception budgets, without knowing L or H."""
    oracle = cache(ask)
    a = 0
    while True:
        record = {} if stats is not None else None
        t = learn(n, size, epsilon, oracle, exceptions=a, stats=record)
        if t is not None:
            if stats is not None:
                stats.update(record, budget=a, total_queries=oracle.cache_info().misses)
            return t
        demand(a < size, 'incorrect leaf bound or nonmonotone oracle')
        a = min(size, max(1, 2*a))
