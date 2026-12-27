"""A deterministic membership learner for frequent one-sign interactions.

All membership points depend only on n, size and the precision input.
The constants in the worst-case theorem give very large samples. For the
common exact regime prefer prime_components.learn with adaptive probes.
"""
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations
from math import comb, prod
from sys import maxsize

import integrity
from residual import bias_words
from sections import subsets
from slot_search import solve
from trees import bits, ceil_log, demand, summary, unfold


@dataclass(frozen=True)
class Precision:
    n: int
    size: int
    b: int

    @property
    def accuracy(self):
        return Fraction(100*self.n, 1 << self.b)

    @property
    def rho(self):
        return Fraction(1, 1 << (16*self.b))

    @property
    def eta(self):
        return self.rho/(128*self.n)

    @property
    def tau(self):
        return self.rho**4/((1 << 18)*self.n**3)

    @property
    def zeta(self):
        return Fraction(1, 1 << (3*self.b))

    @property
    def coefficient(self):
        e = self.rho**2*self.eta/(256*self.n)
        return e**2/(16*self.size)

    @property
    def bias(self):
        return min(self.tau/(4*self.size**4), self.coefficient/self.size)

    def depth(self, width):
        return max(width, ceil_log(self.size)+16*self.b)


def prepare(n, words, ask):
    """The multiset, its pair corners and the entire oracle transcript."""
    full = (1 << n)-1
    hist = Counter(words)
    demand(hist and all(0 <= v <= full for v in hist), 'bad sample')
    inputs = set(hist)
    if len(inputs) != 1 << n:
        for a, b in combinations(bits(full), 2):
            for x in hist:
                inputs.update((x ^ a, x ^ b, x ^ a ^ b))
    answers = {z: int(ask(z)) for z in sorted(inputs)}
    demand(all(v in (0, 1) for v in answers.values()), 'Boolean answers')
    return hist, answers


def interactions(n, hist, answers, tau):
    """Compute the two thresholded graphs by four-corner evaluation."""
    edges = [], []
    tests = ((0, 0, 0, 1), (0, 1, 1, 1))
    threshold = 2*tau*sum(hist.values())
    for i, j in combinations(range(n), 2):
        a, b = 1 << i, 1 << j
        count = [0, 0]
        for z, times in hist.items():
            x = z & ~(a | b)
            row = answers[x], answers[x | a], answers[x | b], answers[x | a | b]
            for side in (0, 1):
                if row == tests[side]:
                    count[side] += times
        for side in (0, 1):
            if count[side] >= threshold:
                edges[side].append((i, j))
    return tuple(integrity.graph(n, g) for g in edges)


def partition(graphs, cap):
    """Stop as soon as a decomposition on either side succeeds."""
    for t in range(cap+1):
        for k in range(t+1):
            for dual, adj in enumerate(graphs):
                mask = integrity.solve(adj, k, t-k)
                if mask is not None:
                    pieces = tuple(integrity.parts(adj, ((1 << len(adj))-1) ^ mask))
                    return dual, mask, pieces, t
    return None


def transform(mask, table):
    """Unnormalized Walsh transform, indexed by subsets of mask."""
    for i in bits(mask):
        for a in subsets(mask ^ i):
            x, y = table[a], table[a | i]
            table[a], table[a | i] = x+y, x-y


def decreasing(mask, table):
    """Clip and sort in each axis. Prior axis orders are preserved."""
    for z in table:
        table[z] = min(1, max(0, table[z]))
    for i in bits(mask):
        for a in subsets(mask ^ i):
            if table[a] < table[a | i]:
                table[a], table[a | i] = table[a | i], table[a]


def marginal(mask, negative, total, coefficient):
    """Reconstruct one conditional zero-probability table.

    negative counts sample words labeled zero. The total includes
    words of BOTH labels. Retain multiplicities of the original sample.
    """
    table = dict.fromkeys(subsets(mask), 0)
    for x, weight in negative.items():
        table[x & mask] += weight
    transform(mask, table)
    threshold = 2*coefficient*total
    for x in table:
        if abs(table[x]) < threshold:
            table[x] = 0
    transform(mask, table)
    table = {x: Fraction(y, total) for x, y in table.items()}
    decreasing(mask, table)
    return table


def block_lists(precision, controls, pieces, hist, answers, dual):
    """Make candidate negative sets, one product per control cell."""
    full = (1 << precision.n)-1
    negative = {(full ^ z if dual else z): c for z, c in hist.items()
                if answers[z] == dual}
    total = sum(hist.values())
    def average(mask):
        return marginal(mask, negative, total, precision.coefficient)
    density = average(controls)
    tables = [(m, average(m | controls)) for m in pieces]
    for x in subsets(controls):
        if density[x] < precision.rho/4:
            yield x, None
            continue
        rows = []
        for m, table in tables:
            s = frozenset(z for z in subsets(m) if table[z | x] >= precision.eta)
            rows.append((m, s))
        yield x, tuple(rows)


class Program:
    """Block policies with independent logical histories and physical replay."""

    def __init__(self, mask, negative, zeta):
        self.mask = mask
        self.negative = negative
        self.zeta = zeta
        self.width = mask.bit_count()
        self.states = 0
        self.cost, self.expected = self.plan(-1)
        self.rounds = []
        j = 1
        while j < self.width:
            lost, tree = self.plan(j)
            self.rounds.append((j, lost, tree))
            j *= 2

    def plan(self, horizon):
        """Expected total probes on negatives (-1), or count of misses.

        Internal policies use -1 for a miss, 0 for safety, 1 for a forced
        positive. A miss is never emitted as an output leaf.
        """
        def play(free, x, left):
            possible = 1 << free.bit_count()
            mass = sum((x | y) in self.negative for y in subsets(free))
            if not mass:
                return 0, 1
            if possible-mass <= self.zeta*possible:
                return 0, 0
            if not left:
                return mass, -1
            winner = None
            drop = left-1 if left > 0 else -1
            for i in bits(free):
                a, low = yield free ^ i, x, drop
                b, high = yield free ^ i, x | i, drop
                price = a+b+(mass if left < 0 else 0)
                if winner is None or price < winner[0]:
                    winner = price, (i, low, high)
            return winner
        result, states = solve((self.mask, 0, horizon), play)
        self.states += states
        return result

    def step(self, known, ones):
        """Return (next bit, None) or (0, label). Recompute from the start."""
        if isinstance(self.expected, int):
            return 0, self.expected
        for j, _, bounded in self.rounds:
            for z in (self.expected, bounded):
                for _ in range(j):
                    if isinstance(z, int):
                        break
                    i, low, high = z
                    if not known & i:
                        return i, None
                    z = high if ones & i else low
                if isinstance(z, int) and z >= 0:
                    return 0, z
        # The last round reads the whole block. No repeated physical probes.
        rest = self.mask & ~known
        if rest:
            return rest & -rest, None
        return 0, int((ones & self.mask) not in self.negative)


def compile_or(precision, blocks, stats):
    """Return a one-bit-at-a-time policy. No oracle calls or hidden tree."""
    if blocks is None:
        return lambda _tested, _ones: (0, 1)
    dimension = sum(mask.bit_count() for mask, _ in blocks)
    mass = Fraction(prod(len(s) for _, s in blocks), 1 << dimension)
    if mass < precision.accuracy/8:
        stats['small_product'] += 1
        return lambda _tested, _ones: (0, 1)
    plans = [Program(mask, s, precision.zeta) for mask, s in blocks]
    stats['states'] += sum(q.states for q in plans)
    limit = 2049*precision.depth(max((q.width for q in plans), default=0))

    def move(tested, ones):
        for plan in plans:
            i, value = plan.step(tested, ones)
            if i:
                if tested.bit_count() >= limit:
                    stats['truncated'] += 1
                    return 0, 0
                return i, None
            if value == 1:
                return 0, 1
        return 0, 0
    return move


def expand(controls, policies, dual):
    """A fresh occurrence of both children at every branching node."""
    def advance(state):
        known, word = state
        free = controls & ~known
        if free:
            i = free & -free
        else:
            policy = policies[word & controls]
            i, value = policy(known ^ controls, word & ~controls)
            if not i:
                return value ^ dual
        demand(not known & i, 'repeated probe')
        lo, hi = (known | i, word), (known | i, word | i)
        return (i, hi, lo) if dual else (i, lo, hi)
    return unfold((0, 0), advance)


def assemble(precision, hist, answers, cap, stats):
    graphs = interactions(precision.n, hist, answers, precision.tau)
    choice = partition(graphs, cap)
    if choice is None:
        return None
    dual, controls, pieces, level = choice
    policies = {x: compile_or(precision, blocks, stats)
                for x, blocks in block_lists(precision, controls, pieces, hist, answers, dual)}
    t = expand(controls, policies, dual)
    size, depth = summary(t)
    width = max((m.bit_count() for m in pieces), default=0)
    demand(depth <= controls.bit_count()+2049*precision.depth(width), 'depth cap')
    stats.update(level=level, dual=dual, controls=controls.bit_count(),
                 blocks=len(pieces), width=width, cells=len(policies), leaves=size, depth=depth)
    return t


def layer_count(n, size):
    """Number of distinct words near the ends, costed before any queries."""
    r = size//2
    if 2*r >= n:
        return 1 << n
    return 2*sum(comb(n, j) for j in range(r+1))


def layers(n, size, ask, info):
    """A complete sign from the first and last floor(size/2)+1 layers."""
    full = (1 << n)-1
    r = size//2
    answers = {}
    for j in range(min(r, n)+1):
        for subset in combinations(bits(full), j):
            y = sum(subset)
            for x in (y, full ^ y):
                if x not in answers:
                    answers[x] = int(ask(x))
                    demand(answers[x] in (0, 1), 'Boolean answers')
    pos, neg = [], []
    for z, label in answers.items():
        if label and z.bit_count() <= r and all(not answers[z ^ i] for i in bits(z)):
            pos.append(z)
        if not label and (full ^ z).bit_count() <= r:
            if all(answers[z | i] for i in bits(full ^ z)):
                neg.append(full ^ z)
    # A missing positive row would force > r distinct negative rows,
    # and then every negative row has size at most r.
    dual = int(len(neg) > r)
    rows = neg if dual else pos
    relevant = 0
    for row in rows:
        relevant |= row
    demand(relevant.bit_count() < size, 'size promise')
    def move(state):
        free, word = state
        if not free:
            good = full ^ word if dual else word
            return int(any(not h & ~good for h in rows)) ^ dual
        i = free & -free
        return i, (free ^ i, word), (free ^ i, word | i)
    tree = unfold((relevant, 0), move)
    count, depth = summary(tree)
    info.update(method='layers', dual=dual, leaves=count, depth=depth,
                positive=len(pos), negative=len(neg), queries=len(answers), solved=True)
    return tree


def sample_bound(n, size, epsilon):
    """Preflight a run without allocating the sample or calling the oracle."""
    epsilon = Fraction(epsilon)
    demand(n >= 1 and size >= 1 and 0 < epsilon < 1, 'parameters')
    small = layer_count(n, size)
    if small < 1 << n and small <= 2*(n+1)**4:
        return 'layers', small
    p = Precision(n, size, ceil_log(100*n/epsilon))
    m = max(1, ceil_log(2*n/p.bias))
    return 'tables', min(1 << n, (1+3*comb(n, 2)) << (2*m))


def learn(n, size, epsilon, ask, *, cap=None, stats=None):
    """Write an ordinary approximating tree. Its size may exceed size.

    The fixed samples are polynomial in n, size and 1/epsilon, with very
    large powers. This code holds the transcript in memory. Check
    sample_bound first. A supplied cap can stop the graph search.
    A None result means cap exhaustion. All work after queries is offline.
    """
    epsilon = Fraction(epsilon)
    demand(n >= 1 and size >= 1 and 0 < epsilon < 1, 'parameters')
    cap = n if cap is None else cap
    demand(isinstance(cap, int) and cap >= 0, 'cap')
    method, limit = sample_bound(n, size, epsilon)
    p = Precision(n, size, ceil_log(100*n/epsilon))
    # Test the actual multiset length, since the corner-query upper
    # bound may overcount. Nothing has been allocated or queried yet.
    if method == 'layers':
        rows = limit
    else:
        degree = max(1, ceil_log(2*n/p.bias))
        rows = 1 << min(n, 2*degree)
    if rows > maxsize:
        raise OverflowError("The fixed sample exceeds Python's container length. "
                            "Check sample_bound before running the learner.")
    if method == 'layers':
        return layers(n, size, ask, stats if stats is not None else {})
    words = bias_words(n, p.bias)
    hist, answers = prepare(n, words, ask)
    demand(len(answers) <= limit, 'query budget')
    info = Counter(sample=len(words), queries=len(answers), b=p.b)
    t = assemble(p, hist, answers, min(n, cap), info)
    if stats is not None:
        stats.update(dict(info), method='tables', solved=t is not None)
    return t
