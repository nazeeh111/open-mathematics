"""Deterministic increasing-target learner for successive fits.

The only target input is oracle(word), where the word is an integer mask.
Nodes of the result are (one_bit_mask, low, high). Leaves are the integers
0 and 1. The code reuses the project's mask, query-cache and tree routines.
Use Python 3.10+. Exact parameters are integers and Fraction instances.
"""
from collections import deque
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import cache
from math import isqrt
from pathlib import Path
from sys import path

SOURCE = Path(__file__).resolve().parents[2] / "repetition" / "code"
path.insert(0, str(SOURCE))
import batches
import popular

predict = popular.predict


@dataclass(frozen=True)
class Plan:
    depth: int
    floor: Q
    mass: Q
    influence: Q
    discrepancy: Q
    rounds: int
    max_states: int
    t: int
    experimental: bool


@dataclass(frozen=True)
class Run:
    tree: tuple | int
    plan: Plan
    query_count: int
    primes: tuple
    leaves: int
    depths: tuple
    states: tuple
    losses_pruned: tuple
    weak_tests: tuple
    early_stops: int
    capped: bool


class _Exceeded(Exception):
    pass


def plan_for(n, s, epsilon, *, t=None, stress=None):
    """Use the proof parameters, or override only the two admission cutoffs.

    A pair stress=(minimum_mass_ratio,minimum_influence_ratio) is for
    measurement only. It does not carry the theorem's accuracy guarantee.
    """
    if type(n) is not int or n < 0 or type(s) is not int or s < 1:
        raise ValueError("n must be nonnegative and s positive")
    if not isinstance(epsilon, Q) or not 0 < epsilon < 1:
        raise ValueError("epsilon must be a Fraction strictly between 0 and 1")
    L = batches._ceil_log2(2*s)
    u = batches._ceil_log2(2/epsilon)
    if t is None:
        t = 1 + isqrt(u-1)
    if type(t) is not int or not 1 <= t <= u:
        raise ValueError("require 1 <= t <= ceil(log2(2/epsilon))")
    h, alpha, beta = L+u+12, Q(1, 1 << (u+5)), Q(1, 1 << t)
    c0, tau = beta / (256*s), beta / (32*h)
    nu = alpha * min(c0,tau) / 64
    k, d = batches._ceil_log2(4 / c0), 2*h
    b = (d+k-1)//k
    q = 1+k//b
    base = (8*h << b) / tau
    assert base.denominator == 1
    B = int(base)
    # One phase tag per inside coordinate. Outside slots are padded.
    active = (1 << (2*d))*(1+2*q)**(5*d)*(1+2*q*B)**(4*k)
    cap = 1+2*n*active
    mass, influence = c0/2, tau/2
    if stress is not None:
        mass, influence = map(Q, stress)
        if not 0 < mass <= 1 or not 0 < influence <= 1:
            raise ValueError("stress cutoffs must belong to (0,1]")
    return Plan(h, alpha, mass, influence, nu/(2*s*s), (u+t-1)//t,
                cap, t, stress is not None)


def _fit(start_ones, start_free, s, plan, lookup):
    queue = deque([popular.ROOT])
    options = {popular.ROOT: []}
    constants = {}
    unused_mass = weak = 0

    def measure(ones, free):
        lo, hi = lookup(ones), lookup(ones | free)
        if lo == hi:
            return Q(lo), {}
        changes = dict.fromkeys(batches._bits(free), 0)
        pos = total = 0
        for z in batches.discrepancy_words(free, plan.discrepancy):
            x = ones | z
            label = lookup(x)
            pos += label
            total += 1
            for i in changes:
                changes[i] += label ^ lookup(x ^ i)
        return Q(pos, total), {i: Q(c, total) for i,c in changes.items()}

    while queue:
        face = queue.popleft()
        mask, value = face
        free = start_free ^ mask
        pos, influences = measure(start_ones | value, free)
        p = min(pos, 1-pos)
        depth = mask.bit_count()
        w = p + plan.floor
        constants[face] = p / (1 << depth), int(2*pos > 1)
        if face == popular.ROOT:
            root_weight = w
        if depth >= plan.depth or not influences:
            continue
        if w < (1 << depth)*plan.mass*root_weight:
            unused_mass += 1
            continue
        for i,score in influences.items():
            if score < plan.influence*w:
                weak += 1
                continue
            options[face].append(i)
            for child in popular._children(face,i):
                if child in options:
                    continue
                if len(options) >= plan.max_states:
                    raise _Exceeded
                options[child] = []
                queue.append(child)

    # Root-weighted losses avoid giving an extra vote to a deep leaf.
    table = {}
    for face in reversed(options):
        best = {1: constants[face]}
        for i in options[face]:
            low, high = popular._children(face, i)
            for a,(lc,_) in table[low].items():
                for b,(hc,_) in table[high].items():
                    size = a+b
                    if size <= s and (size not in best or lc+hc < best[size][0]):
                        best[size] = lc+hc, (i,a)
        table[face] = best
    root = table[popular.ROOT]
    k = min(root, key=lambda k: (root[k][0],k))
    return popular._emit(table,k), len(options), unused_mass, weak


def learn(n, s, epsilon, oracle, *, t=None, stress=None, record=None):
    """Fit and refine using one global membership cache. No supplied tree."""
    plan = plan_for(n,s,epsilon,t=t,stress=stress)
    raw = 0

    def guarded(word):
        nonlocal raw
        if raw >= (n+1)*s:
            raise _Exceeded
        raw += 1
        return oracle(word)

    knowledge = batches._Knowledge(n, guarded)

    @cache
    def lookup(word):
        try:
            return knowledge.look(word)
        except batches._Restart:
            # The newly learned row already covers this word. Unlike a
            # frozen-table optimizer no previously computed entry changes.
            return knowledge.look(word)

    states, mass_stops, weak, depths = [], [], [], []
    early_stops = 0
    tree = 0
    full = (1 << n)-1
    capped = False
    try:
        for _ in range(plan.rounds):
            states.append(0)
            mass_stops.append(0)
            weak.append(0)
            written = 0
            deepest = 0

            def step(node, ones, free, new):
                nonlocal written, deepest, early_stops
                if type(node) is int:
                    if not new:
                        if lookup(ones) == lookup(ones | free):
                            node = lookup(ones)
                            early_stops += 1
                        else:
                            node, used, skipped, losses = _fit(
                                ones, free, s, plan, lookup)
                            states[-1] += used
                            mass_stops[-1] += skipped
                            weak[-1] += losses
                            new = True
                    if type(node) is int:
                        written += 1
                        deepest = max(deepest, n-free.bit_count())
                        return node
                i, lo, hi = node
                assert i & free
                return i, (lo,ones,free ^ i,new), (hi,ones | i,free ^ i,new)

            tree = batches._expand((tree,0,full,False),step)
            depths.append((written,deepest))
            if record is not None:
                record(tree)
            if states[-1] == 0:
                break
    except _Exceeded:
        capped = True
        tree, written = 0, 1
    return Run(tree, plan, raw, tuple(knowledge.primes), written, tuple(depths),
               tuple(states), tuple(mass_stops), tuple(weak), early_stops, capped)
