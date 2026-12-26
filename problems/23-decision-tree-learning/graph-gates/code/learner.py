"""Ordinary decision trees from hidden graph gates.

Call learn(n, s, eps, oracle, d=2) here. Each bit position is a one-hot
mask. The oracle receives an integer word. Only the recovery algorithm
consults it. Neither the expression nor the internal schedules remain in
the returned decision tree.
"""
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from math import ceil
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "weighted-gates" / "code"))
from preferred import build, reduce_terms
from prices import unfold, width
from recover import identify
from core import bits, require, run, subs, support
from scheduler import Plan, Probe, enabling, exact_mass, literal


POWER = 512


def union(masks):
    word = 0
    for c in masks:
        word |= c
    return word


def minimal(sets):
    """The inclusion-minimal sets, in deterministic order."""
    result = []
    for item in sorted(set(sets), key=lambda c: (c.bit_count(), c)):
        if not any(a & item == a for a in result):
            result.append(item)
    return tuple(result)


def shrink(edges, i, high):
    """Restrict a positive edge list by the indicated literal."""
    return minimal(e & ~i for e in edges if high or not e & i)


def packing(edges, fees):
    """Maximal matching to copies on an inclusion-minimal vertex cover."""
    vertices = union(edges)
    cover = vertices
    for i in bits(vertices):
        if all(e & (cover ^ i) for e in edges):
            cover ^= i
    free = vertices ^ cover
    paid = 0
    matches = {}
    for i in bits(cover):
        count = fees[i]
        group = 0
        available = union(e for e in edges if e & i) & free
        for j in bits(available):
            group |= j
            free ^= j
            count -= 1
            if count == 0:
                break
        if count == 0:
            paid |= i
        matches[i] = group
    require(not free & union(e for e in edges if e & (cover ^ paid)))
    return cover, paid, matches


def request(h, flip, low, high):
    return Probe(h, False, high, low) if flip else Probe(h, False, low, high)


def plan_y(active, forced, edges, flip, stats):
    """Ask singletons and the matched vertices, then solve the small game."""
    fees = {i: h.fee for i, h in active.items()}
    cover, prepaid, matches = packing(edges, fees)
    stats["goals"] += 1
    stats["matched"] += prepaid.bit_count()
    stats["reservations"] += sum(m.bit_count() for m in matches.values())
    stats["max_cover"] = max(stats["max_cover"], cover.bit_count())
    stats["max_cover_fee"] = max(stats["max_cover_fee"],
                                 sum(fees[i] for i in bits(cover | forced)))
    table = {}

    def solve(g, early):
        key = g, early
        if key in table:
            return table[key]
        if not g:
            return 0, flip
        if g[0] == 0:
            return 0, not flip
        # Ask early slots before clearing new singleton terms.
        if early:
            moves = early & -early
        elif g[0].bit_count() == 1:
            moves = g[0]
        else:
            moves = union(g)
            stats["max_core"] = max(stats["max_core"], moves.bit_count())
        best = None
        for i in bits(moves):
            a, low = yield solve(shrink(g, i, False), early & ~i)
            b, high = yield solve(shrink(g, i, True), early & ~i)
            cost = fees[i] + max(a, b)
            if best is None or cost < best[0]:
                best = cost, request(active[i], flip, low, high)
        table[key] = best
        return best

    fee, root = run(solve(edges, prepaid))
    stats["residual_states"] += len(table)
    for i in bits(forced):
        fee += fees[i]
        root = request(active[i], flip, root, not flip)
    return fee, root


@dataclass(frozen=True)
class Graph:
    terms: tuple
    x: int
    y: int
    initial: int
    cross: dict
    raw: tuple
    inside: tuple

    def activated(self, ones):
        return self.initial | union(self.cross[i] for i in bits(ones))

    def profiles(self):
        """Each activation set occurs in a negative term. Project once per set."""
        negative = [c for b, c in self.terms if not b]
        tried = set()
        for n in negative:
            for more in subs((n & self.y) & ~self.initial):
                a = self.initial | more
                if a in tried:
                    continue
                tried.add(a)
                allowed = sum(i for i in bits(self.x) if not self.cross[i] & ~a)
                for z in minimal(c & allowed for c in negative):
                    j = allowed ^ z
                    if self.activated(j) == a:
                        yield j, a

    def residual(self, a):
        return tuple(e for e in self.inside if not e & a)


def split(terms, x):
    raw, inside, cross = [], [], {i: 0 for i in bits(x)}
    y = support(terms) ^ x
    initial = 0
    for b, e in terms:
        if not b:
            continue
        require(1 <= e.bit_count() <= 2)
        if not e & y:
            raw.append(e)
        elif e & x:
            cross[e & x] |= e & y
        elif e.bit_count() == 1:
            initial |= e
        else:
            inside.append(e)
    return Graph(terms, x, y, initial, cross, tuple(sorted(raw)),
                 tuple(sorted(inside)))


@dataclass(frozen=True)
class Move:
    """A lazy analogue of Probe. Only the chosen successor is constructed."""
    key: object
    guess: bool
    strategy: object
    bit: int
    known: int
    ones: int

    def go(self, answer):
        one = bool(answer) != self.guess
        return self.strategy.step(self.known | self.bit, self.ones | (self.bit if one else 0))


@dataclass
class Strategy:
    graph: Graph
    flip: bool
    active: dict
    plans: dict
    weights: tuple

    def step(self, known=0, ones=0):
        g = self.graph
        zeros = known ^ ones
        if any(not e & ~ones for e in g.raw):
            return not self.flip
        for e in g.raw:
            if e & zeros:
                continue
            left = e & ~known
            # The one-sets only have to contain the observed ones.
            def mass(i):
                return sum(w for j, w in self.weights if not (i & j or ones & ~j))
            i = max(bits(left), key=mass)
            break
        else:
            a = g.activated(ones)
            for i in bits(g.x & ~known):
                if g.cross[i] & ~a:
                    break
            else:
                return self.plans[a][1]
        block = self.active[i]
        require(self.flip in block.free_labels)
        key = block.raw if len(block.chain) == 1 else block
        return Move(key, self.flip, self, i, known, ones)


def trial(terms, active, flip, stats):
    """Every return carries a certified fee, including at a failed pin."""
    if not support(terms):
        require(len(terms) == 1)
        return 0, terms[0][0] != flip
    x = sum(i for i in bits(support(terms)) if flip in active[i].free_labels)
    g = split(terms, x)
    weights, plans = [], {}
    for j, a in g.profiles():
        if a not in plans:
            plans[a] = plan_y(active, a, g.residual(a), flip, stats)
        weights.append((j, 1 << (a.bit_count()+plans[a][0])))
    require(weights)
    stats["profiles"] += len(weights)
    stats["max_profiles"] = max(stats["max_profiles"], len(weights))
    strategy = Strategy(g, flip, active, plans, tuple(weights))
    upper = sum(w for _, w in weights).bit_length()
    return upper, strategy.step()


def gate(g, active, raw, horizon, k, stats):
    """The calling convention is shared with the disjoint-substitution planner."""
    flip = width(g.terms, True) > k
    require(k == 2 and width(g.terms, not flip) <= 2)
    terms = tuple(sorted((b != flip, c) for b, c in g.terms))
    stats["graph_gates"] += 1
    stats["dual"] += int(flip)
    fee, root = trial(terms, active, flip, stats)
    mode = "profiles"
    for j, h in active.items():
        if h.chain:
            continue
        pins = enabling(g, active, j)
        if pins is None:
            continue
        stats["pin_trials"] += 1
        # Pin the logical gate to zero at this position in the chosen orientation.
        side = reduce_terms(terms, j, 0)
        a, failure = trial(side, active, flip, stats)
        if max(h.fee, 1+a) < fee:
            fee = max(h.fee, 1+a)
            root = h.root
            for bit, b in reversed(pins):
                root = Probe(bit, b, failure, root) if b else Probe(bit, b, root, failure)
            mode = "pins"
    stats["protected"] += int(mode == "pins")
    return Plan(root, max(1, fee), raw, mode=mode)


def compile_tree(g, s, eps, d=2):
    require(s >= 1 and 0 < eps < 1 and d >= 2)
    raw = support(g.terms)
    if not raw:
        return g.outputs(0), {}
    margin = (ceil(2/Fraction(eps))-1).bit_length()
    budget = POWER*(s-1).bit_length()
    horizon = min(raw.bit_count(), 3*(budget+margin))
    env = {i: literal(i) for i in bits(raw)}
    log = Counter()
    p = run(build(g, env, d, 2, horizon, log, gate))
    require(set(p.terms) == set(g.terms) and p.fee <= budget)
    cutoff = min(horizon, 3*(p.fee+margin))
    tree, worst, missed = unfold(p, cutoff, p.fee)
    require(missed <= Fraction(eps)/2)
    return tree, dict(log=dict(log), horizon=horizon, cutoff=cutoff,
                      fee=p.fee, used=worst, missing=exact_mass(missed))


def learn(n, s, eps, oracle, d=2):
    """Learn an ordinary tree from the oracle. The cutoff may lose monotonicity."""
    require(n >= 0 and s >= 1 and 0 < eps < 1 and d >= 2)
    g, ask = identify(n, s, oracle, d, 2)
    tree, info = compile_tree(g, s, eps, d)
    return tree, dict(oracle=dict(ask.events), compiler=info)
