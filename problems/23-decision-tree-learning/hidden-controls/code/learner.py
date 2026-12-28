"""Ordinary decision trees from examples or fixed queries.

Words are nonnegative integers with bit 0 first. A tree is a bool or a
tuple (one_bit_mask, zero_child, one_child). No representation of the
target is passed to the searches. Costs include failed calls.
"""
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as Q
from pathlib import Path
from random import SystemRandom
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "partial-trees" / "code"))
from sampling import Words, check, log_up, positions
from by_rank import describe, predict


@dataclass(frozen=True)
class Plan:
    n: int
    k: int
    eps: Q
    eta: Q
    delta: Q
    grid: int      # bit count per weighted position draw
    P: int         # inverse lower bound on the probability of progress
    H: int         # required number of large tests
    depth: int     # depth allowance for the randomized search
    B: int         # work multiplier for each unit of hidden cost
    base: int = 8  # work multiplier per unit of depth

    def length(self, batch=False):
        return min(self.n, self.H + self.k*self.P if batch else self.depth)

    def sample_size(self):
        d = self.length()
        return ceilq(32 * 4**d * (4+(d+3)*log_up(2*self.n+1)) / self.delta**2)

    def work(self, d, z):
        return self.base**(d+1) * self.B**(z+1)


def ceilq(x):
    return -(-x.numerator // x.denominator)


def bound(n, k, epsilon, *, width=1, mean=None, hybrid=False):
    """Paper parameters. Supply a width, or a hereditary mean bound."""
    check(n >= 1 and k >= 0 and 0 < epsilon < 1, "invalid instance")
    eps = Q(1, 1 << log_up(1/min(Q(epsilon), Q(1,4))))
    k = min(n, k)
    if mean is None:
        w = width
        check(isinstance(w, int) and w > 0 and not hybrid, "invalid width")
        w = min(w, n)
        M = w*2**w
        m, A = 8*M, 4*M
        eta, zeta = Q(1, 16*w*m*m*A), Q(1, 2048*w*m)
    else:
        check(isinstance(mean, int) and mean > 0, "invalid mean")
        M = min(mean, n)
        W, A = 2*M*M, 12*M
        m = 8*W
        eta, zeta = Q(1, 64*W*m*A), Q(1, 2048*W*m)
        if hybrid:
            eta, zeta = Q(1, 4*M), Q(1, 4*M*(1+log_up(8/eps)))
    tau = min(eta, zeta)*eps/4096
    ell = log_up(8*(3+2*M)/tau)
    cutoff = 3*(k+ell)+2*M*ell
    delta = tau/2**min(cutoff+2, log_up(2*n))
    P = ceilq(16*(1+A/zeta))
    H = ceilq(512*log_up(8/eps)/eta**2)
    d = H+3*(k+log_up(8/eps))
    return Plan(n, k, eps, eta, delta, log_up(2*n*P), P, H, min(n,d), 100*P)


def observations(words, n):
    counts = Counter()
    for word, answer in words:
        check(isinstance(word, int) and 0 <= word < 1 << n, "input out of range")
        check(answer in (True, False), "nonbinary label")
        counts[word, bool(answer)] += 1
    return tuple((x, y, amount) for (x, y), amount in counts.items())


def select(rows, mask, ones):
    return tuple(row for row in rows if row[0] & mask == ones)


def measure(rows, free, delta):
    """Return label frequency and lower scores in common integral units."""
    den = sum(m for _, _, m in rows) or 1
    yes = sum(m for _, y, m in rows if y)
    d, a = delta.denominator, delta.numerator
    weights = {}
    for i in positions(free):
        signed = sum(m if (bool(i & x) == y) else -m for x, y, m in rows)
        weights[i] = max(0, abs(signed)*d-den*a)
    return Q(yes, den), weights, den*d


def run_frames(frame):
    """Run child requests without a call-stack bound on tree depth."""
    held, reply = [], None
    while True:
        try:
            child = frame.send(reply)
        except StopIteration as done:
            if not held:
                return done.value
            frame, reply = held.pop(), done.value
        else:
            held.append(frame)
            frame, reply = child, None


def glue(order, children):
    """Write the block in order, suppressing tests with equal constant children."""
    for i in reversed(order):
        paired = {}
        for x, child in children.items():
            if x & i:
                continue
            high = children[x|i]
            paired[x] = child if type(child) is bool and child is high else (i,child,high)
        children = paired
    return children[0]


class Search:
    def __init__(self, plan, *, batch=False, coins=None, cap=None):
        self.plan = plan
        self.batch = batch
        self.coins = SystemRandom() if coins is None else coins
        self.initial = cap
        self.units = self.trials = self.rejects = self.timeouts = 0
        self.chosen = []

    def tick(self, deadline):
        if deadline is not None and self.units >= deadline:
            return False
        self.units += 1
        return True

    def draw(self, weights):
        res = self.plan.grid
        left = self.coins.getrandbits(res)*sum(weights.values())
        for i, value in weights.items():
            left -= value << res
            if left < 0:
                return i
        raise ArithmeticError("empty weighted interval")

    def solve(self, rows, free, d, z, deadline):
        if not self.tick(deadline):
            return None
        cfg = self.plan
        mean, weights, scale = measure(rows, free, cfg.delta)
        e = min(mean, 1-mean)
        if not free or d == 0 or e <= cfg.eps/4:
            return mean >= Q(1,2)
        order = sorted(weights, key=lambda j: -weights[j])
        top = order[0]
        if 2*weights[top] >= cfg.eta*e*scale:
            children = []
            for ones in (0, top):
                child = yield self.solve(select(rows,top,ones), free^top, d-1, z, deadline)
                if child is None:
                    return None
                children.append(child)
            return top, *children
        if not z or not weights[top]:
            return None
        if self.batch:
            mask = 0
            for j, i in enumerate(order[:z], 1):
                if not self.tick(deadline):
                    return None
                self.trials += 1
                mask |= i
                children, ones = {}, mask
                while True:
                    tree = yield self.solve(select(rows,mask,ones), free^mask, d,
                                            z-j, deadline)
                    if tree is None:
                        self.rejects += 1
                        break
                    children[ones] = tree
                    if not ones:
                        self.chosen.append((mask,j))
                        return glue(order[:j],children)
                    ones = (ones-1)&mask
            return None
        while self.tick(deadline):
            self.trials += 1
            i = self.draw(weights)
            ans = self.coins.getrandbits(1)
            stop = min(deadline, self.units + cfg.work(d-1,z-1))
            tried = yield self.solve(select(rows,i,ans*i), free^i, d-1, z-1, stop)
            if tried is None:
                self.rejects += 1
                self.timeouts += self.units >= stop
                continue
            # Once a trial returns, a failure on the other side propagates.
            other = yield self.solve(select(rows,i,(1-ans)*i), free^i, d-1, z, deadline)
            if other is None:
                return None
            self.chosen.append((i,ans))
            return (i,other,tried) if ans else (i,tried,other)
        return None

    def run(self, data):
        cfg = self.plan
        table = observations(data, cfg.n)
        if self.batch:
            d, z = min(cfg.H,cfg.n), min(cfg.n,cfg.P*cfg.k)
            cap = self.initial
        else:
            d, z = cfg.length(), cfg.k
            cap = self.initial if self.initial is not None else cfg.work(d,z)
        tree = run_frames(self.solve(table, (1<<cfg.n)-1, d, z, cap))
        info = dict(rows=sum(m for _,_,m in table), units=self.units, trials=self.trials,
                    rejected=self.rejects, timeouts=self.timeouts,
                    committed=len(self.chosen), failed=tree is None)
        if tree is not None:
            info.update(describe(tree))
        return tree, info


def queries(n, k, epsilon, leaves, oracle, *, width=1, mean=None, hybrid=False):
    """Fixed deterministic queries for k individual hidden bits and a leaf bound."""
    cfg = bound(n, k, epsilon, width=width, mean=mean, hybrid=hybrid)
    check(isinstance(leaves, int) and leaves >= 1, "invalid leaf bound")
    # Subcube discrepancy at most beta, including all adaptive choices of face.
    beta = cfg.delta/(2**(cfg.length(batch=True)+4)*leaves)
    words = Words(n, beta)
    freq, answers = Counter(words), {}
    for x in freq:
        answers[x] = oracle(x)
    data = ((x,answers[x]) for x,count in freq.items() for _ in range(count))
    tree, info = Search(cfg, batch=True).run(data)
    check(tree is not None, "target exceeded the guaranteed regime")
    info.update(queries=len(answers), full_cube=words.exact)
    return tree, info


def examples(n, k, epsilon, sample, *, width=1, mean=None, hybrid=False,
             coins=None, pilot=1024, rounds=6):
    """The full learner, with optional finite pilots and fresh validation.

    sample() supplies (word,label) with a new independent uniform word.
    Use rounds=0 to skip pilots. The final theoretical sample can be enormous.
    """
    check(rounds >= 0 and pilot > 0 and 0 < epsilon < 1, "pilot parameters")
    coins = SystemRandom() if coins is None else coins
    cfg = bound(n,k,epsilon,width=width,mean=mean,hybrid=hybrid)
    count = 0
    for j in range(rounds):
        test = Plan(n,cfg.k,cfg.eps,Q(1,1+j),Q(1,2**(5+j)),48,64,min(n,12+3*j),
                    min(n,16+3*j),8)
        train = pilot*2**j
        tree, info = Search(test,coins=coins,cap=8*train).run(sample() for _ in range(train))
        count += train
        if tree is None:
            continue
        valid = ceilq(2*(5+j)/cfg.eps**2)
        errors = sum(predict(tree, x) != y for x,y in (sample() for _ in range(valid)))
        count += valid
        if 2*errors <= cfg.eps*valid:
            info.update(pilot=j+1, observations=count, checked=valid, mistakes=errors)
            return tree, info
    size = cfg.sample_size()
    tree, info = Search(cfg,coins=coins).run(sample() for _ in range(size))
    info.update(pilot=0, observations=count+size)
    return (False if tree is None else tree), info
