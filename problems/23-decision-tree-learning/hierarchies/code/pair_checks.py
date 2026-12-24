"""Exact replay on increasing functions and families with repeated slots."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
import json

import controls
from blocks import Instance
from controls import Closure, pairs, project
from core import Oracle, bits, predict, require, shape, subs, support
from optimum import optimum, truth
from structure import extremal, tables


def test_group(z, g):
    """Independently check both extension and the total pivot count."""
    seen = set()
    used = set()
    facts = set(pairs(z.known))
    before = len(facts)
    individual = Counter()
    subtotal = 0
    for x in subs(g):
        cell = project(z, g, x)
        reference = extremal(cell.domain, cell.val)
        # A constant cell's sole term is also the projection of a parent term.
        require(reference == cell.known)
        for a in sorted(cell.known):
            b, r = a
            pins = x if b else g ^ x
            lifts = [(y, c) for y, c in z.known if y == b and c & g & ~pins == 0
                     and (c & ~g) == r]
            require(lifts)
            individual.update(lifts)
        for p, q, j in pairs(cell.known):
            possible = {(P, N, k) for P, N, k in facts if k == j and
                        (P & ~g) == p and (N & ~g) == q and
                        (P & (g ^ x)) == 0 and (N & x) == 0}
            require(possible and not (seen & possible))
            seen.update(possible)
            used.add((x, p, q))
            subtotal += 1
    require(len(used) == subtotal <= len(seen) <= before)
    return subtotal, max(individual.values())


def full(n):
    count = Counter()
    first = {}
    universe = (1 << n)-1
    for t in tables(n):
        o = optimum(n, t)

        def f(x):
            return bool((t >> x) & 1)

        a, report = controls.learn(n, o.leaves, Fraction(1, 4), f, terminals=False)
        require(truth(n, lambda x: predict(a.tree, x)) == t)
        signed = extremal(universe, f)
        require(set(a.terms) == signed)
        require(shape(a.tree)["leaves"] >= o.leaves)
        log = report["log"]
        for k in ("rejected", "calls", "batches", "projected", "updates", "pivotal"):
            count[k] += log[k]
        count["cases"] += 1
        count["points"] += 1 << n
        if not n or support(signed) != universe:
            continue
        # Reconstruct candidate groups on genuinely full knowledge.
        z = Instance(Oracle(f), universe, 0, signed)
        method = Closure(z, signed)
        choices = set(method.grow(i, n) for i in bits(universe))
        valid = [g for g in subs(universe) if g and not method.violation(g)]
        width = min(map(int.bit_count, valid))
        require(min(map(int.bit_count, choices)) == width)
        for i in bits(universe):
            found = method.grow(i, n)
            require(all(not found & ~g for g in valid if g & i))
        count["root_"+str(width)] += 1
        first.setdefault(width, hex(t))
        for g in choices:
            added, peak = test_group(z, g)
            count["closures"] += 1
            count["pairs"] += added
            if peak > 1:
                count["duplicate_signed_terms"] += 1
    require(count["cases"] == (2, 3, 6, 20, 168, 7581)[n])
    return dict(n=n, first=first, **count)


def blocked(m):
    """All distinct cross pairs except the cycle of forbidden edges."""
    mask = (1 << m)-1

    def f(x):
        a, b = x & mask, x >> m
        return any(b & ~(i | (i << 1 if i < 1 << (m-1) else 1)) for i in bits(a))

    return f


def example(n, s, f, cap, terminal):
    seen = set()

    def membership(x):
        require(0 <= x < 1 << n and x not in seen)
        seen.add(x)
        return f(x)

    a, r = controls.learn(n, s, Fraction(1, 4), membership, limit=cap, terminals=terminal)
    require(r["oracle"]["membership"] == len(seen))
    require(all(predict(a.tree, x) == f(x) for x in range(1 << n)))
    dom = (1 << n)-1
    require(set(a.terms) == extremal(dom, f))
    state = Instance(Oracle(f), dom, 0, set(a.terms))
    c = Closure(state, state.known)
    width = min(c.grow(i, n).bit_count() for i in bits(dom))
    return dict(n=n, s=s, checked=1 << n, terms=len(a.terms), root=width, tree=shape(a.tree),
                **r)


def family():
    # A dominant raw test with a cofactor that has incomparable leaders.
    # In each four-input gate, 01 and 10 lead to different children.
    def f(x):
        if x & 1:
            return bool(x >> 1)
        if (x >> 1 & 7).bit_count() < 2:
            return False
        for i in (4, 9):
            ctrl = (x >> i) & 3
            if ctrl != 2:
                return ctrl == 3 or (ctrl == 1 and ((x >> (i+2)) & 7).bit_count() >= 2)
        return bool(x >> 14 & 1)

    # Four address bits. Different triples can use the same data bits.
    mid = [sum(v) for v in combinations(bits(15), 2)]
    slots = dict(zip(mid, (7, 14, 28, 56, 49, 35)))

    def address(x):
        u = x & 15
        if u not in slots:
            return u.bit_count() > 2
        return ((x >> 4) & slots[u]).bit_count() >= 2

    result = dict(switch=example(15, 1 << 15, f, 4, True),
                  address=example(10, 46, address, 4, False),
                  combined=example(10, 46, address, 4, True))
    for m in (4, 5):
        r = example(2*m, 1 << (2*m), blocked(m), 2*m, False)
        require(r["root"] == 2*m)
        result[f"cycle_{m}"] = r
    return result


if __name__ == "__main__":
    print(json.dumps(dict(families=family(), through_five=[full(n) for n in range(6)]),
                     sort_keys=True, indent=2))
