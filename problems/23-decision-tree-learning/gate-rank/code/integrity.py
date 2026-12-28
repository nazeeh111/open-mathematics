"""Component-size approximation with the exact deletion budget.

An adjacency tuple contains one neighbor mask per vertex. Vertex names in
the routines are powers of two. The randomness interface is getrandbits(k).
All branching trees are traversed with explicit stacks.
"""
from collections import Counter, deque
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import ceil, comb
from random import SystemRandom

from trees import bits, demand


def graph(n, edges):
    """Construct the tuple from ordinary zero-based pairs."""
    rows = [0]*n
    for i, j in edges:
        demand(0 <= i < n and 0 <= j < n and i != j, 'simple edges')
        rows[i] |= 1 << j
        rows[j] |= 1 << i
    return tuple(rows)


def validate(adj):
    n = len(adj)
    for j, row in enumerate(adj):
        demand(0 <= row < 1 << n and not row & (1 << j), 'invalid neighbor mask')
        for i in bits(row):
            demand(adj[i.bit_length()-1] & (1 << j), 'asymmetric graph')


def border(adj, live, region):
    seen = 0
    for i in bits(region):
        seen |= adj[i.bit_length()-1]
    return seen & live & ~region


def component(adj, live, start):
    seen = todo = start
    while todo:
        i = todo & -todo
        new = adj[i.bit_length()-1] & live & ~seen
        todo = (todo ^ i) | new
        seen |= new
    return seen


def parts(adj, live):
    while live:
        c = component(adj, live, live & -live)
        yield c
        live ^= c


def evaluate(adj, cut):
    full = (1 << len(adj))-1
    demand(0 <= cut <= full, 'invalid cut')
    return max((c.bit_count() for c in parts(adj, full ^ cut)), default=0)


def residual_max_source(net, s, t):
    """Integral flow by shortest augmenting paths. Last cut is the largest."""
    value = 0
    while True:
        prev = {s: None}
        queue = deque([s])
        while queue and t not in prev:
            i = queue.popleft()
            for j, c in net[i].items():
                if c > 0 and j not in prev:
                    queue.append(j)
                    prev[j] = i
        if t not in prev:
            break
        chain = []
        j = t
        while j != s:
            chain.append((prev[j], j))
            j = prev[j]
        inc = min(net[i][j] for i, j in chain)
        value += inc
        for i, j in chain:
            net[i][j] -= inc
            net[j][i] += inc
    # Any minimum source side must exclude all vertices that can reach t.
    bad = {t}
    queue = deque([t])
    while queue:
        i = queue.popleft()
        for j in net[i]:
            if j not in bad and net[j][i] > 0:
                bad.add(j)
                queue.append(j)
    demand(s not in bad, 'residual path')
    return value, set(range(len(net))) - bad


def minimum(adj, live, required, marked):
    """Largest connected minimizer of |boundary| + |marks inside|."""
    demand(required and not required & ~live, 'source')
    active = list(bits(live))
    idx = {x: 2*j for j, x in enumerate(active)}
    source, sink = 2*len(idx), 2*len(idx)+1
    net = [{} for _ in range(sink+1)]
    inf = 2*len(idx)+1

    def arc(i, j, cap):
        net[i][j] = net[i].get(j, 0)+cap
        net[j].setdefault(i, 0)

    for i in active:
        a = idx[i]
        arc(a, a+1, 1)
        if i & required:
            arc(source, a+1, inf)
        if i & marked:
            arc(a+1, sink, 1)
        for j in bits(adj[i.bit_length()-1] & live):
            arc(a+1, idx[j], inf)
    cost, side = residual_max_source(net, source, sink)
    region = sum(i for i in active if idx[i]+1 in side)
    result = component(adj, region, required & -required)
    demand(not required & ~result, 'disconnected source')
    demand(cost == border(adj, live, result).bit_count()+(result & marked).bit_count(),
           'cut and region disagree')
    return result, cost


def cover(adj, live, root, marked, b, limit, stats=None):
    """Dominate every rooted set of boundary <= b and marked fee <= limit."""
    info = stats if stats is not None else Counter()
    stack = [(live, root, b, limit)]
    while stack:
        universe, forced, left, cap = stack.pop()
        info['cover_nodes'] += 1
        if min(left, cap) < 0 or (marked & forced).bit_count() > cap:
            continue
        if not left:
            q = component(adj, universe, root)
            if (marked & q).bit_count() <= cap:
                info['cover_outputs'] += 1
                yield q
            continue
        q, cost = minimum(adj, universe, forced, marked)
        info['flows'] += 1
        if cost > cap:
            continue
        outside = border(adj, universe, q)
        if not outside:
            info['cover_outputs'] += 1
            yield q
            continue
        v = outside & -outside
        stack.append((universe, q | v, left, cap))
        stack.append((universe ^ v, q, left-1, cap-1))


def small(adj, live, root, b, order, stats):
    """Enumerate only connected regions, including each admissible one."""
    stack = [(root, 0)]
    while stack:
        inside, excluded = stack.pop()
        stats['direct_nodes'] += 1
        new = border(adj, live, inside) & ~excluded
        if not new:
            yield inside
            continue
        i = new & -new
        if inside.bit_count() < order:
            stack.append((inside | i, excluded))
        if excluded.bit_count() < b:
            stack.append((inside, excluded | i))


def trace_list(adj, live, root, marked, b, j, stats):
    """A list covering every size-j intersection, possibly with extras."""
    if j > marked.bit_count():
        return
    for q in cover(adj, live, root, marked, b, b+j, stats):
        for chosen in combinations(bits(q & marked), j):
            stats['trace_rows'] += 1
            yield sum(chosen)


def thinning(adj, live, root, b, marked, upper, lower, x, y, cutoff, stats):
    """One halving step with integer thresholds.

    Trace sizes <= upper must drop to <= x. Sizes >= lower must
    remain >= y. The proof supplies thresholds forcing success.
    For experiments with other thresholds return None on failure.
    """
    n = len(adj)
    demand(0 <= x and 0 <= y <= cutoff and upper < lower, 'thresholds')
    terms = []
    # An upper term is violated above x, a lower term below y.
    for j in range(min(upper, marked.bit_count())+1):
        terms.extend((s, True) for s in trace_list(adj, live, root, marked, b, j, stats))
    for j in range(lower, min(cutoff, marked.bit_count())+1):
        terms.extend((s, False) for s in trace_list(adj, live, root, marked, b, j, stats))

    @cache
    def tails(r, need):
        """Number of bit strings of length r and weight >= need."""
        if need <= 0:
            return 1 << r
        if need > r:
            return 0
        return sum(comb(r, k) for k in range(need, r+1))

    def weight(row, keep, free):
        # All probabilities use the denominator 2^n even after insertions.
        s, high = row
        m, r = (s & keep).bit_count(), (s & free).bit_count()
        bad = tails(r, x+1-m) if high else (1 << r)-tails(r, y-m)
        return bad << (n-r)

    keep, free = 0, marked
    paid = value = sum(weight(row, keep, free) for row in terms)
    for i in bits(marked):
        free ^= i
        zero = sum(weight(row, keep, free) for row in terms)
        one = 2*value-zero
        demand(min(zero, one) >= 0, 'conditional weight')
        if one < zero:
            keep |= i
        value = min(zero, one)
        # Every larger trace must reach this size before becoming too small.
        for s in trace_list(adj, live, root, keep | free, b, cutoff, stats):
            terms.append((s, False))
            charge = weight(terms[-1], keep, free)
            paid += charge
            value += charge
            stats['insertions'] += 1
        demand(value <= paid, 'thinning potential')
    demand(value == sum(weight(row, keep, 0) for row in terms), 'final potential')
    stats['thinnings'] += 1
    stats['certified'] += int(paid < 1 << n)
    return keep if value == 0 else None


def deterministic(adj, live, root, b, order, slack, stats):
    """Rooted catalogue with a deterministic size guarantee."""
    # Choosing the direct method is important for both small orders
    # and the final bound on the number of recursive calls.
    scale = Fraction(order)
    threshold = (1 << 24)*b/slack**4
    if scale < threshold:
        yield from small(adj, live, root, b, order, stats)
        return
    marks = live
    allowance = Fraction(0)
    while scale >= 2*threshold:
        d = Fraction(1)
        while (d/2)**4*scale >= b:
            d /= 2
        upper, lower = (1+allowance)*scale, (1+slack-allowance)*scale
        cap = ceil(4*scale)+32*(len(adj)+1).bit_length()
        marks = thinning(adj, live, root, b, marks, int(upper), ceil(lower),
                         int((upper+d*scale)/2), ceil((lower-d*scale)/2), cap, stats)
        demand(marks is not None, 'thinning guarantee')
        scale /= 2
        allowance += d
    demand(allowance <= slack/4, 'summed discrepancy')
    limit = b+int((1+slack/4)*scale)
    for q in cover(adj, live, root, marks, b, limit, stats):
        demand(q.bit_count() <= (1+slack)*order, 'oversized region')
        yield q


def sampling_exponent(order, b, slack):
    """None denotes direct branching, h denotes probability 2^(-h)."""
    ratio = Fraction(order, 64*b)*slack
    if ratio <= 2:
        return None
    return (ratio.numerator//ratio.denominator).bit_length()-1


def catalogue(adj, live, root, b, order, slack, rng, stats):
    """Return only regions with at most the allowed enlarged order."""
    if rng is None:
        yield from deterministic(adj, live, root, b, order, slack, stats)
        return
    h = sampling_exponent(order, b, slack)
    if h is None:
        yield from small(adj, live, root, b, order, stats)
        return
    marks = sum(i for i in bits(live) if not rng.getrandbits(h))
    limit = b+((4*order + (1 << h)-1) >> h)
    stats['samples'] += 1
    stats['marks'] += marks.bit_count()
    for q in cover(adj, live, root, marks, b, limit, stats):
        if q.bit_count() <= (1+slack)*order:
            stats['kept'] += 1
            yield q


def options(adj, live, budget, order, slack, rng, stats):
    """A None exit denotes that the remainder already fits."""
    stats['nodes'] += 1
    cap = int((1+slack)*order)
    large = [c for c in parts(adj, live) if c.bit_count() > cap]
    if not large:
        yield None
        return
    if len(large) > budget:
        return
    # Each discarded component already fits. Every exact witness on the
    # rest must delete any vertex of degree at least order+budget.
    big = sum(large)
    center = max(bits(big), key=lambda i: (adj[i.bit_length()-1] & big).bit_count())
    if (adj[center.bit_length()-1] & big).bit_count() >= order+budget:
        stats['forced'] += 1
        yield big ^ center, budget-1, center
        return
    region = next(c for c in large if c & center)
    yield big ^ center, budget-1, center
    for b in range(1, budget-len(large)+2):
        for q in catalogue(adj, region, center, b, order, slack, rng, stats):
            boundary = border(adj, big, q)
            demand(q & center and 1 <= boundary.bit_count() <= b, 'candidate boundary')
            stats['replacement'] += 1
            yield big ^ (q | boundary), budget-b, boundary


def one_run(adj, budget, order, slack, rng, stats):
    """No recursion limit and no sharing of random choices between calls."""
    full = (1 << len(adj))-1
    stats['rounds'] += 1
    stack = [(0, options(adj, full, budget, order, slack, rng, stats))]
    while stack:
        cut, choices = stack[-1]
        try:
            item = next(choices)
        except StopIteration:
            stack.pop()
            continue
        if item is None:
            demand(cut.bit_count() <= budget and evaluate(adj, cut) <= (1+slack)*order,
                   'invalid decomposition')
            return cut
        remain, left, extra = item
        demand(not extra & cut and left >= 0, 'accounting')
        stack.append((cut | extra, options(adj, remain, left, order, slack, rng, stats)))
    return None


def solve(adj, budget, order, slack=1, *, randomized=False, confidence=4,
          rng=None, stats=None):
    """Deterministic by default. Every feasible instance succeeds.
    In randomized mode the chance of failure on a feasible instance is
    at most exp(-confidence) assuming independent fair random bits.
    Every returned mask has at most budget vertices. Its remaining
    components have size <= floor((1+slack)*order).
    """
    validate(adj)
    n = len(adj)
    slack = Fraction(slack)
    demand(0 <= budget <= n and 0 <= order <= n and 0 < slack <= 1, 'bounds')
    demand(isinstance(confidence, int) and confidence >= 1, 'confidence')
    if not order:
        return (1 << n)-1 if budget == n else None
    if randomized:
        rng = SystemRandom() if rng is None else rng
    else:
        demand(rng is None, 'supply rng only in randomized mode')
    info = Counter()
    answer = None
    for _ in range(confidence << budget):
        answer = one_run(adj, budget, order, slack, rng, info)
        if answer is not None or not info['samples']:
            break
    if stats is not None:
        stats.update(info)
    return answer


def find(adj, slack=1, *, cap=None, randomized=False, rng=None, stats=None, confidence=None):
    """Search by increasing sum. Returns (mask, trial sum) or None.

    Without a cap the answer always exists. In deterministic mode the
    trial sum is at most the optimum. In randomized mode this holds
    except with probability at most exp(-confidence). The expected
    time estimate for increasing sums uses the default confidence.
    """
    validate(adj)
    n = len(adj)
    slack = Fraction(slack)
    demand(0 < slack <= 1, 'slack')
    if cap is None:
        cap = n
    demand(isinstance(cap, int) and 0 <= cap, 'cap')
    cap = min(cap, n)
    # This many repetitions more than covers the search growth factor.
    if confidence is None:
        confidence = 64 + 4*(slack.denominator//slack.numerator).bit_length()
    for level in range(n+1):
        if level > cap:
            return None
        for budget in range(level+1):
            order = level-budget
            cut = solve(adj, budget, order, slack, randomized=randomized, rng=rng,
                        confidence=confidence, stats=stats)
            if cut is not None:
                return cut, level
    return None
