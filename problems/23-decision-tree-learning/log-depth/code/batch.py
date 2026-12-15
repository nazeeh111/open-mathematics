"""An exact, finite version of the signed sets in Sections 3 and 4.

pi[i][j] is represented by the order of i's positions when ranked
against j. The negative prefix is drawn from pi[j][i]. Bit positions
are numbered from zero and query callbacks supply one bit at a time.
"""
from functools import cache
from itertools import combinations, permutations, product
from math import comb


def require(test, why):
    if not test:
        raise ArithmeticError(why)


def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()-1
        mask ^= b


def field(start, size):
    return ((1 << size)-1) << start


def read(ask, first, width):
    return sum(ask(first+j) << j for j in range(width))


def choose(q):
    """Choose the minimizing outgoing orders for a single source bucket."""
    if q not in (2, 4, 8):
        raise ValueError("small exhaustive verifier, q must be 2, 4 or 8")
    sets = [sum(1 << i for i in S) for S in combinations(range(q), q//2)]
    costs = [0]*len(sets)
    # Each factor is scaled by 2^q so that every update stays integral.
    mult = [3**i * 2**(q-i) for i in range(q+1)]
    pool = []
    for perm in permutations(range(q)):
        prefix = 0
        # Caching one rank per half-set makes the later minima cheap.
        rank = bytearray(len(sets))
        for j, pos in enumerate(perm, 1):
            bit = 1 << pos
            for i, mask in enumerate(sets):
                if bit & mask and not prefix & mask:
                    rank[i] = j
            prefix |= bit
            if j > q//2:
                break
        pool.append((perm, bytes(rank)))
    weights = [1]*len(sets)
    history = []
    orders = []
    for _ in range(q-1):
        best = None
        for perm, ranks in pool:
            total = sum(w*mult[r] for w, r in zip(weights, ranks))
            if best is None or total < best[0]:
                best = total, perm, ranks
        total, perm, ranks = best
        require(total <= 3 * (sum(weights) << q), "failed moment bound")
        weights = [w*mult[r] for w, r in zip(weights, ranks)]
        costs = [x+r for x, r in zip(costs, ranks)]
        orders.append(perm)
        history.append(total)
    require(max(costs) < 5*q and len(sets) == comb(q, q//2), "width")
    return tuple(orders), tuple(history)


def weighted_orders(q):
    """At each rank cover at least half the remaining weighted half-sets."""
    if q < 2 or q & (q-1):
        raise ValueError("q must be a power of two at least 2")
    sets = [sum(1 << i for i in S) for S in combinations(range(q), q//2)]
    weights = [1]*len(sets)
    orders, trace = [], []
    cumulative = [0]*len(sets)
    for _ in range(q-1):
        unranked = set(range(q))
        remaining = list(range(len(sets)))
        order = []
        cost = [0]*len(sets)
        while unranked:
            scores = {i: 0 for i in unranked}
            for j in remaining:
                for i in bits(sets[j]):
                    scores[i] += weights[j]
            first = min(unranked, key=lambda i: (-scores[i], i))
            require(2*scores[first] >= sum(weights[j] for j in remaining),
                    "failed hit average")
            left = []
            for j in remaining:
                if sets[j] >> first & 1:
                    cost[j] = len(order)
                else:
                    left.append(j)
            remaining = left
            order.append(first)
            unranked.remove(first)
        require(not remaining, "missing hit")
        updated = [v * 3**r * (1 << (q-r)) for v, r in zip(weights, cost)]
        require(sum(updated) <= (sum(weights) << (q+1)), "price")
        cumulative = [a+b for a, b in zip(cumulative, cost)]
        weights = updated
        trace.append(sum(weights))
        orders.append(tuple(order))
    require(max(cumulative) <= 4*q, "sum of zero-based ranks")
    return tuple(orders), tuple(trace)


@cache
def rankings(q):
    orders, history = weighted_orders(q)
    return {(i, j): orders[j-(j > i)]
            for i in range(q) for j in range(q) if i != j}, history


@cache
def system(q):
    pi, _ = rankings(q)
    out = {}
    for i in range(q):
        for positions in combinations(range(q), q//2):
            s = sum(1 << v for v in positions)
            yes = s << (q*i)
            no = field(q*i, q) ^ yes
            for j in range(q):
                if i != j:
                    count = min(pi[i, j].index(v) for v in positions)+1
                    no |= sum(1 << (q*j+u) for u in pi[j, i][:count])
            require(not yes & no and (yes|no).bit_count() <= 6*q, "bad term")
            out[(i, s)] = yes, no
    return out


class Batch:
    """A consecutive batch with private proposals, signals and routing."""
    def __init__(self, q, h, owners, offset=0):
        self.q = q
        self.h = h
        self.key = q+q.bit_length()-1
        self.capacity = q*q//2
        self.route = self.capacity.bit_length()-1
        self.owners = tuple(owners)
        if not 1 <= len(self.owners) <= self.capacity or h <= 0:
            raise ValueError("invalid capacity")
        self.slot = {r: i for i, r in enumerate(self.owners)}
        if len(self.slot) != len(self.owners):
            raise ValueError("owner repeated in batch")
        self.offset = offset
        self.start = offset+len(owners)*self.key
        self.stride = 2*h+self.route
        self.end = self.start+q*q*self.stride
        self.width = self.key+12*h*q+self.route
        self.terms = system(q)

    def signal(self, j):
        return self.start+j*self.stride

    def route_at(self, j):
        return self.signal(j)+2*self.h

    def proposal(self, r):
        return self.offset+self.key*self.slot[r]

    def passes(self, r, ask):
        # Candidate-side tree. In particular it never reads every bucket.
        z = read(ask, self.proposal(r), self.key)
        pair = self.terms.get((z >> self.q, z & ((1 << self.q)-1)))
        if pair is None:
            return False
        yes, no = pair
        for j in bits(yes|no):
            active = all(ask(self.signal(j)+k) for k in range(2*self.h))
            if active != bool(yes >> j & 1):
                return False
        return read(ask, self.route_at(next(bits(yes))), self.route) == self.slot[r]

    def public(self, x):
        # Oracle-side evaluator. Reconstruct the true term from complete
        # buckets. Check negative prefixes from the permutation orders.
        def word(start, length):
            return (x >> start) & ((1 << length)-1)
        q, h = self.q, self.h
        pi, _ = rankings(q)
        buckets = [{t for t in range(q)
                    if word(self.signal(i*q+t), 2*h) == (1 << (2*h))-1}
                   for i in range(q)]
        ok = []
        for i, chosen in enumerate(buckets):
            if len(chosen) != q//2:
                continue
            blocked = False
            for j, test in enumerate(buckets):
                if i != j and test:
                    a = next(k for k, v in enumerate(pi[i, j]) if v in chosen)
                    b = next(k for k, v in enumerate(pi[j, i]) if v in test)
                    if b <= a:
                        blocked = True
                        break
            if not blocked:
                ok.append((i, chosen))
        require(len(ok) <= 1, "two possible terms")
        if not ok:
            return None
        i, chosen = ok[0]
        slot = word(self.route_at(q*i+min(chosen)), self.route)
        if slot >= len(self.owners):
            return None
        s = sum(1 << v for v in chosen)
        owner = self.owners[slot]
        return owner if word(self.proposal(owner), self.key) == (i << q)|s else None

    def prior(self):
        # One fixed owner's probability of passing. Terms are disjoint.
        from fractions import Fraction as Q
        p = Q(1, 1 << (2*self.h))
        return sum(p**yes.bit_count() * (1-p)**no.bit_count()
                   for yes, no in self.terms.values()) / (1 << (self.key+self.route))

    def expansion(self, r):
        """Disjoint integer-mask terms using the first zero of negatives."""
        k = self.proposal(r)
        for (i, s), (yes, no) in self.terms.items():
            slot = self.route_at(next(bits(yes)))
            mask = field(k, self.key)|field(slot, self.route)
            value = (((i << self.q)|s) << k) | (self.slot[r] << slot)
            for j in bits(yes):
                stop = field(self.signal(j), 2*self.h)
                mask |= stop
                value |= stop
            negative = tuple(bits(no))
            for first in product(range(2*self.h), repeat=len(negative)):
                m, v = mask, value
                for j, loc in zip(negative, first):
                    a = self.signal(j)
                    m |= field(a, loc+1)
                    v |= field(a, loc)
                yield m, v

    def touched(self, pivots):
        return sum(1 << j for j in range(self.q*self.q)
                   if field(self.signal(j), self.stride) & pivots)

    def charged(self, pivots):
        if self.touched(pivots).bit_count() >= self.capacity:
            return set(self.owners)
        return {r for r in self.owners if pivots & field(self.proposal(r), self.key)}

    def force(self, r, pivots, zeros):
        """Return free bits forcing this owner, given a good refinement.

        zeros lists signal indices with a fixed zero among their prefix
        bits. It is checked by the affine caller, not inferred from pivots.
        """
        require(r not in self.charged(pivots), "charged owner")
        touched = self.touched(pivots)
        (i, s), (yes, no) = next((k, t) for k, t in self.terms.items()
                                if not (t[0] & touched))
        k = self.proposal(r)
        j = self.route_at(next(bits(yes)))
        m = field(k, self.key)|field(j, self.route)
        v = (((i << self.q)|s) << k) | (self.slot[r] << j)
        for loc in bits(yes):
            ones = field(self.signal(loc), 2*self.h)
            m |= ones
            v |= ones
        for loc in bits(no):
            free = field(self.signal(loc), 2*self.h) & ~pivots
            if free:
                m |= free & -free
            else:
                require(loc in zeros, "no protected zero")
        require(not m & pivots and m.bit_count() <= self.width, "invalid force")
        return m, v
