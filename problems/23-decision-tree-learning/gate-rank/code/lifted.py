"""A necessary test for upper-tree prefixes of a small monotone comparator.

A favorable support at a b-leaf records exactly the probes answered b. The
comparator is allowed exceptions. Scan true restricted primes at both signs.
Fit an upper tree only through surviving prefixes, with the terminal errors
charged separately. The optional cap on terminal exceptions can be zero.
"""
from fractions import Fraction
from functools import cache

from flat import ensemble
from trees import bits, ceil_log, demand, unfold


def union_of_primes(full, ask, label, support, order):
    """Test whether support is the union of one to order global label-primes."""
    def yes(m):
        return ask(m if label else full ^ m) == label
    if not yes(support):
        return False
    if all(not yes(support ^ i) for i in bits(support)):
        return True
    if order == 1:
        return False
    atoms = []
    m = support
    while m:
        if yes(m) and all(not yes(m ^ i) for i in bits(m)):
            atoms.append(m)
        m = (m-1) & support
    known = {0}
    for _ in range(min(order, support.bit_count())):
        new = {m | a for m in known for a in atoms}
        if support in new:
            return True
        if new <= known:
            break
        known |= new
    return False


def residual_prime(ask, free, x, label):
    """Minimize only the free coordinates, leaving actual prefix bits fixed."""
    m = (x & free) if label else (free & ~x)
    for i in bits(m):
        if ask(x ^ i) == label:
            x ^= i
            m ^= i
    return m


def on_answer(terms, i, favorable):
    if favorable:
        return tuple(t & ~i for t in terms)
    return tuple(t for t in terms if not t & i)


def learn(n, size, epsilon, ask, *, order=1, exceptions=0, comparator=None, stats=None):
    """Return a tree or None if the chosen structural trial fails.

    size bounds a tree for f. comparator (default size) bounds a tree with
    the stated property. One may set comparator=size**order+exceptions
    if only the existence of a comparator with this property is known.
    Every returned tree satisfies the accuracy requirement under the size
    promise, whether or not the structural trial describes the target.
    """
    demand(n >= 0 and size >= 1 and 0 < epsilon < 1, 'invalid size or accuracy')
    demand(order >= 1 and exceptions >= 0, 'invalid structural trial')
    S = size if comparator is None else comparator
    demand(S >= 1, 'invalid comparator size')
    if stats is not None:
        stats.update(retained=0, terminals=0, blocked=0, fallbacks=0, expanded=0)
    eps = Fraction(epsilon)
    ask = cache(ask)
    full = (1 << n)-1
    d = min(n, ceil_log(8*S/eps))
    D = ceil_log(64*S*size/eps)
    bottom = min(n, 3*(exceptions+ceil_log(8*S/eps)))
    m = ceil_log(128*max(1, n)*S*(size+(1 << exceptions))/eps)
    sample = range(1 << n) if 2*m >= n else tuple(ensemble(n, m))

    @cache
    def valid(b, support):
        return union_of_primes(full, ask, b, support, order)

    def examine(free, ones):
        if not free:
            return 'stop', ask(ones)
        if n-free.bit_count() >= d:
            return 'stop', 0
        if ask(ones) == ask(ones | free):
            return 'stop', ask(ones)
        # Iterating over distinct completions is enough: the probability
        # proof uses the original multiset, reusing this test on duplicates.
        if isinstance(sample, range):
            # All completions appear. Enumerate the residual cube only.
            anchors = [0]
            for i in bits(free):
                anchors += [x | i for x in anchors]
        else:
            anchors = sorted({z & free for z in sample})
        failed = False
        for b in (0, 1):
            fixed = ones if b else full ^ free ^ ones
            seen = set()
            for rest in anchors:
                x = rest | ones
                if ask(x) != b:
                    continue
                # Even a completion covered by a previous failed term
                # can minimize to a different prime with a successful lift.
                t = residual_prime(ask, free, x, b)
                if t.bit_count() > D:
                    continue
                if valid(b, fixed | t):
                    break
                if len(seen) <= exceptions:
                    seen.add(t)
            else:
                if len(seen) > exceptions:
                    # This sign has no observed hit. The other sign can
                    # still supply an accurate terminal at this prefix.
                    failed = True
                    continue
                if not seen:
                    return 'stop', 1-b
                return 'terms', b, tuple(sorted(seen))
        return ('blocked',) if failed else ('internal',)

    first, value, policy = fit_upper(n, S, examine, stats)
    if stats is not None:
        stats.update(upper=value if value <= S else None, states=len(policy),
                     cap=d, batch=(1 << n) if isinstance(sample, range) else len(sample),
                     queries=ask.cache_info().misses)
    if value > S:
        return None

    def probe(key):
        if len(key) == 2:
            free, ones = key
            action = policy[key][1]
            if action[0] == 'test':
                i = action[1]
                return i, (free ^ i, ones), (free ^ i, ones | i)
            if action[0] == 'stop':
                if stats is not None:
                    stats['expanded'] += 1
                return action[1]
            demand(action[0] == 'terms', 'attempt to expand an infeasible state')
            _, b, terms = action
            remaining = bottom
        else:
            b, terms, remaining = key
        if 0 in terms or not terms or not remaining:
            if stats is not None:
                stats['expanded'] += 1
            return b if 0 in terms else 1-b
        i = terms[0] & -terms[0]
        return (i, (b, on_answer(terms, i, not b), remaining-1),
                (b, on_answer(terms, i, bool(b)), remaining-1))
    return unfold(first, probe)


def fit_upper(n, S, examine, stats=None):
    """Minimize the number of upper terminals with all costs above S clipped."""
    full = (1 << n)-1
    # solve yields smaller upper states. The stack is explicit even at deep cuts.
    policy = {}

    def solve(key):
        free, ones = key
        action = examine(free, ones)
        if action[0] != 'internal':
            if stats is not None:
                stats['blocked' if action[0] == 'blocked' else 'terminals'] += 1
                stats['fallbacks'] += int(action[0] == 'terms')
            return (S+1 if action[0] == 'blocked' else 1), action
        if stats is not None:
            stats['retained'] += 1
        best, choice = S+1, ('blocked',)
        for i in bits(free):
            a = yield (free ^ i, ones)
            if a >= best:
                continue
            b = yield (free ^ i, ones | i)
            if a+b < best:
                best, choice = a+b, ('test', i)
                if best == 2:
                    break
        return best, choice

    first = (full, 0)
    stack = [(first, solve(first))]
    value = None
    while stack:
        key, gen = stack[-1]
        try:
            child = gen.send(value)
        except StopIteration as stop:
            policy[key] = stop.value
            value = stop.value[0]
            stack.pop()
        else:
            if child in policy:
                value = policy[child][0]
            else:
                stack.append((child, solve(child)))
                value = None
    return first, value, policy
