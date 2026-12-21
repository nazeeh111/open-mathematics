"""Membership-only synthesis for a hidden read-once threshold formula.

The identification step implements Bshouty, Hancock, Hellerstein and
Karpinski's root separation argument with all pairs tested at once.
Input assignment masks start at the least significant bit. A formula
is a variable index, a Boolean constant, or a pair (k, children).
An ordinary tree is a Boolean leaf or a triple (bit, left, right).
"""
from dataclasses import dataclass
from fractions import Fraction
from gates import require


def bits(x):
    while x:
        b = x & -x
        yield b
        x ^= b


class Inconsistent(ValueError):
    """The answers do not fit the required learner subroutine."""


def ensure(cond):
    if not cond:
        raise Inconsistent("inconsistent threshold decomposition")


class Interpolate:
    def __init__(self, n, oracle):
        self.universe = (1 << n)-1
        self.oracle = oracle
        self.calls = self.nodes = 0
        self.node_cap = 2*n+1

    def ask(self, x):
        self.calls += 1
        return bool(self.oracle(x))

    @staticmethod
    def minimum(q, f):
        # Monotone deletion in the same raw coordinate order throughout.
        ensure(f(q))
        for b in bits(q):
            if f(q ^ b):
                q ^= b
        return q

    def blocks(self, domain, witness, f):
        # witness is a minimal blocking set. f has the opposite polarity.
        off = domain ^ witness
        alt = {b: self.minimum(off | b, f) for b in bits(witness)}
        ensure(alt)
        one = any(not (p & q) for p in alt.values() for q in alt.values())

        def separate(p, q):
            if one:
                return not (p & q)
            union = p | q
            return all(f(union ^ x) for x in bits(p & q))

        groups = []
        todo = witness
        while todo:
            x = todo & -todo
            group = x
            for y in bits(todo ^ x):
                if not separate(alt[x], alt[y]):
                    group |= y
            groups.append(group)
            todo ^= group
        return groups

    def step(self, on, off):
        self.nodes += 1
        ensure(self.nodes <= self.node_cap and not (on & off))
        d = self.universe ^ (on | off)

        def yes(x):
            return self.ask(on | x)

        def no(z):
            return not yes(d ^ z)

        if not yes(d):
            return False
        if yes(0):
            return True
        s = self.minimum(d, yes)
        x = s & -s
        t = self.minimum((d ^ s) | x, no)
        ensure(s & t == x)
        if s == t:
            return x.bit_length()-1
        left = self.blocks(d, s, no)
        right = self.blocks(d, t, yes)
        ls = next(g for g in left if g & x)
        rt = next(g for g in right if g & x)
        # Children correspond to all k minterm parts and the m-k
        # blocking parts outside the distinguished child.
        plan = [(s ^ p, t ^ rt) for p in left]
        plan += [(s ^ ls, t ^ q) for q in right if q != rt]
        ensure(len(plan) >= 2)
        return len(left), [(on | a, off | b) for a, b in plan]

    def learn(self, on=0, off=0):
        # Each result stores the syntactic formula and its checked support.
        stack = [(on, off, 0, 0)]
        results = []
        while stack:
            positive, negative, k, m = stack.pop()
            if not m:
                step = self.step(positive, negative)
                if type(step) is not tuple:
                    results.append((step, 0 if type(step) is bool else 1 << step))
                    continue
                threshold, plan = step
                stack.append((positive, negative, threshold, len(plan)))
                stack.extend((a, b, 0, 0) for a, b in reversed(plan))
                continue
            children = []
            seen = 0
            for f, sub in results[-m:]:
                ensure(type(f) is not bool and not seen & sub)
                ensure(not sub & (positive | negative))
                children.append(f)
                seen |= sub
            del results[-m:]
            results.append(((k, tuple(children)), seen))
        ensure(len(results) == 1)
        return results[0][0]


def fold(f, variable, gate):
    stack = [(f, 0)]
    result = []
    while stack:
        t, m = stack.pop()
        if m:
            block = result[-m:]
            del result[-m:]
            result.append(gate(t, block))
        elif type(t) is tuple:
            k, sub = t
            stack.append((k, len(sub)))
            stack.extend((g, 0) for g in reversed(sub))
        else:
            result.append(variable(t))
    return result[0]


def support(f):
    return fold(f, lambda i: 0 if type(i) is bool else 1 << i, lambda k, gs: sum(gs))


def value(f, x):
    return fold(f, lambda i: i if type(i) is bool else bool(x >> i & 1),
                lambda k, gs: sum(gs) >= k)


def collapse(f):
    def combine(k, children):
        out = []
        for g in children:
            if type(g) is tuple and ((k == 1 and g[0] == 1) or
                    (k == len(children) and g[0] == len(g[1]))):
                out.extend(g[1])
            else:
                out.append(g)
        return (len(out) if k == len(children) else k), tuple(out)
    return fold(f, lambda x: x, combine)


def pure(f):
    if type(f) in (int, bool):
        return True
    k, children = f
    return k in (1, len(children)) and all(type(v) is int for v in children)


def ordered(f):
    return fold(f, lambda x: x,
                lambda k, gs: (k, tuple(sorted(gs, key=lambda g: not pure(g)))))


def first_unknown(f, known, raw):
    # A frame stores the next threshold, children, index and count so far.
    # The orientation of a literal is fixed by its immediate parent.
    stack = []
    while True:
        if type(f) is tuple:
            k, gs = f
            stack.append((k, gs, 1, 0))
            f = gs[0]
            continue
        if type(f) is bool:
            answer = f
        else:
            b = 1 << f
            if not known & b:
                if not stack:
                    return f, True
                k, gs, _, _ = stack[-1]
                return f, k <= len(gs)+1-k
            answer = bool(raw & b)
        while stack:
            k, gs, j, wins = stack.pop()
            wins += answer
            if wins >= k:
                answer = True
            elif wins + len(gs)-j < k:
                answer = False
            else:
                stack.append((k, gs, j+1, wins))
                f = gs[j]
                break
        else:
            return answer


def run(f, x):
    known = mistakes = 0
    while True:
        t = first_unknown(f, known, x)
        if type(t) is bool:
            return t, known.bit_count(), mistakes
        i, high = t
        b = 1 << i
        require(not known & b)
        known |= b
        mistakes += bool(x & b) == high


def cutoff(s, eps):
    ensure(s >= 1 and 0 < eps <= 1)
    r = 1+10*(s-1).bit_length()
    m = 0
    while eps * (1 << m) < 1:
        m += 1
    return 3*(r+m)


@dataclass
class Stats:
    leaves: int = 0
    depth: int = 0
    cut_mass: Fraction = Fraction(0)
    max_charges: int = 0


def construct(f, budget):
    stats = Stats()

    stack = [(None, 0, 0, 0)]
    output = []
    while stack:
        parent, known, raw, charges = stack.pop()
        if parent is not None:
            right = output.pop()
            output.append((parent, output.pop(), right))
            continue
        step = first_unknown(f, known, raw)
        d = known.bit_count()
        if type(step) is bool or d == budget:
            stats.leaves += 1
            stats.depth = max(stats.depth, d)
            stats.max_charges = max(stats.max_charges, charges)
            if type(step) is bool:
                output.append(step)
            else:
                stats.cut_mass += Fraction(1, 1 << d)
                output.append(False)
            continue
        i, charged = step
        bit = 1 << i
        require(not known & bit)
        a = known | bit
        stack.extend(((i, 0, 0, 0), (None, a, raw | bit, charges + charged),
                      (None, a, raw, charges + (not charged))))
    require(len(output) == 1)
    return output[0], stats


def predict(tree, x):
    while type(tree) is not bool:
        i, u, v = tree
        tree = v if (x >> i) & 1 else u
    return tree


def proper(n, s, eps, oracle):
    """Only oracle calls here, via the identification routine."""
    learner = Interpolate(n, oracle)
    g = ordered(collapse(learner.learn()))
    h, stats = construct(g, cutoff(s, eps))
    return h, stats, learner.calls
