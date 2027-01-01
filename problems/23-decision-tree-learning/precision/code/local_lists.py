"""Uniform-example learner using influence intervals and pivotal words.

An input word is an integer mask. A leaf is 0 or 1, an internal node
is (one_bit_mask, low, high). Counts use exact rational arithmetic.
Small-cube checks may supply all words once as the sample.
"""
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import lru_cache
from itertools import chain, combinations
from math import comb


def ceil_log(x):
    return (x-1).bit_length()


def code_len(v):
    return 2*((v+1).bit_length()-1)+1


def bits(mask):
    while mask:
        i = mask & -mask
        yield i
        mask ^= i


def submasks(mask):
    u = mask
    while u:
        yield u
        u = (u-1) & mask


def predict(tree, word):
    node = tree
    while type(node) is tuple:
        i, lo, hi = node
        node = hi if word & i else lo
    return node


@dataclass(frozen=True)
class Stats:
    pos: Q
    influences: dict
    pairs: dict


class Sample:
    """Store labels and sample columns compactly and count on demand."""
    def __init__(self, n, examples):
        self.n = n
        self.full = (1 << n)-1
        self.count = len(examples)
        if not self.count:
            raise ValueError("at least one example is required")
        self.pop = (1 << self.count)-1
        self.labels = 0
        self.columns = dict.fromkeys(bits(self.full), 0)
        for index, (x, y) in enumerate(examples):
            if not 0 <= x <= self.full or y not in (0,1):
                raise ValueError("word outside cube or nonbinary label")
            marker = 1 << index
            if y:
                self.labels |= marker
            for i in bits(x):
                self.columns[i] |= marker

    def measure(self, face):
        pins, values = face
        relevant = self.pop
        for i in bits(pins):
            column = self.columns[i]
            relevant &= column if values & i else self.pop ^ column
        count = relevant.bit_count()
        scale = Q(1 << pins.bit_count(), self.count)
        pos = min(Q(1), scale * (self.labels & relevant).bit_count())
        influences = {}
        pairs = {}
        free = self.full ^ pins
        for i in bits(free):
            yi = self.labels ^ self.columns[i]
            influences[i] = scale * abs(count-2*(yi & relevant).bit_count())
            for j in bits(free & (i-1)):
                z = (yi ^ self.columns[j]) & relevant
                pairs[i|j] = scale * abs(count-2*z.bit_count())
        return Stats(pos, influences, pairs)


@lru_cache(maxsize=16)
def thresholds(depth):
    eta = Q(1, 1 << (depth+8))
    levels = [Q(1, 1 << t) for t in range(depth+1)]
    return [(q-eta,q+eta) for q in levels]


def lists(stats, depth, *, all_names=True, max_pool=None):
    """Return the cheapest interval and anchor pools at this face.

    The two keyword overrides are diagnostic restrictions only. Dropping
    lists can invalidate the general coverage guarantee.
    """
    I, J = stats.influences, stats.pairs
    levels = thresholds(depth)
    intervals, anchors = {}, {}

    def offer(table, mask, fee):
        if mask and (max_pool is None or mask.bit_count() <= max_pool):
            table[mask] = min(table.get(mask, fee), fee)

    if all_names:
        offer(intervals, sum(I), 2)
    lows = [sum(i for i,q in I.items() if q >= low) for low,_ in levels]
    highs = [sum(i for i,q in I.items() if q <= high) for _,high in levels]
    for a, high in enumerate(highs):
        fixed = 2+code_len(a)
        for b in range(a, depth+1):
            offer(intervals, high & lows[b], fixed+code_len(b))
    named = 0
    for t, seeds in enumerate(lows):
        if seeds.bit_count() > (1 << (2*t+2)):
            continue
        for i in bits(seeds & ~named):
            pool = i | sum(j for j in I if j != i and 2*J[i|j] >= I[i])
            m = pool.bit_count()
            if m <= 1+32*(t+1):
                offer(anchors, pool, 2+code_len(t)+2*t+2+m)
                named |= i
    return intervals, anchors


def affordable(pools, remaining, slots):
    """All nonempty segments, priced including the actual answer bits."""
    intervals, anchors = pools
    fees = {}

    def offer(mask, price):
        fee = price + mask.bit_count()
        if fee <= remaining:
            fees[mask] = min(fees.get(mask, fee), fee)

    for pool, base in intervals.items():
        names = list(bits(pool))
        N = 1
        for k in range(1, min(len(names), slots)+1):
            N += comb(len(names), k)
            fee = base + code_len(k)+ceil_log(N)
            if fee+k > remaining:
                break
            for choice in combinations(names, k):
                offer(sum(choice), fee)
    joint = dict(anchors)
    for (p, a), (q, b) in combinations(anchors.items(), 2):
        u, fee = p|q, 2+a+b
        joint[u] = min(joint.get(u, fee), fee)
    for pool, fee in joint.items():
        if fee+1 > remaining:
            continue
        for mask in submasks(pool):
            if mask.bit_count() <= slots:
                offer(mask, fee)
    return fees


@dataclass(frozen=True)
class Fit:
    tree: int | tuple
    leaves: int
    loss: Q
    prices: dict
    parents: dict

    def trace(self, face):
        path = []
        while face != (0,0):
            parent = self.parents[face]
            path.append((face, self.prices[face]-self.prices[parent]))
            face = parent
        return path[::-1]


def reached(sample, D, budget, *, start=(0,0), all_names=True, max_pool=None):
    """Generate a local table. Its face masks include the initial pins."""
    h = min(D, sample.n-start[0].bit_count())
    layers = [[] for _ in range(h+1)]
    root = start
    layers[0].append(root)
    prices = {root: 0}
    parents = {}
    means = {}
    for d, layer in enumerate(layers):
        for face in layer:
            pins, values = face
            stats = sample.measure(face)
            means[face] = stats.pos
            left = budget-prices[face]
            if d == h or left <= 0:
                continue
            pools = lists(stats, D, all_names=all_names, max_pool=max_pool)
            for mask, fee in affordable(pools, left, h-d).items():
                total = prices[face]+fee
                for value in chain(submasks(mask), (0,)):
                    child = (pins|mask, values|value)
                    if child not in prices:
                        layers[d+mask.bit_count()].append(child)
                    if child not in prices or total < prices[child]:
                        prices[child] = total
                        parents[child] = face

    return layers, prices, parents, means


def fit(sample, s, eps, budget, *, all_names=True, max_pool=None):
    """Use the supplied budget. Consult the root loss if it is too small."""
    if s < 1 or not isinstance(eps, Q) or not 0 < eps < 1 or budget < 0:
        raise ValueError("need s >= 1, rational 0 < eps < 1, budget >= 0")
    D = ceil_log((16*s*eps.denominator+eps.numerator-1)//eps.numerator)
    root = (0,0)
    layers, prices, parents, means = reached(sample, D, budget,
                                             all_names=all_names, max_pool=max_pool)
    table = {}
    for layer in reversed(layers):
        for face in layer:
            pins, values = face
            p = means[face]
            choices = {1: (min(p, 1-p), int(2*p > 1))}
            for i in bits(sample.full ^ pins):
                low, high = (pins|i, values), (pins|i, values|i)
                if low not in table or high not in table:
                    continue
                for a, (lcost, _) in table[low].items():
                    for b, (hcost, _) in table[high].items():
                        size = a+b
                        cost = (lcost+hcost)/2
                        if size <= s and (size not in choices or cost < choices[size][0]):
                            choices[size] = cost, (i,a)
            # A more expensive tree with no fewer leaves never helps.
            best, row = Q(2), {}
            for size, value in sorted(choices.items()):
                if value[0] < best:
                    best, row[size] = value[0], value
            table[face] = row

    def emit(face, size):
        code = table[face][size][1]
        if type(code) is int:
            return code
        i, a = code
        pins, values = face
        return (i, emit((pins|i,values), a), emit((pins|i,values|i),size-a))

    size = min(table[root], key=lambda k: (table[root][k][0], k))
    return Fit(emit(root,size), size, table[root][size][0], prices, parents)
