"""Verify the branching schedule and the two different isolation recurrences."""
from fractions import Fraction as F
from functools import lru_cache
from math import comb
import json
from paths import require, mobius, subsets


def shape(l, k):
    dense = max(0, (3*k-l+1)//2)
    require(0 <= dense <= k)
    pad = l-dense-3*(k-dense)
    result = "B"*dense+"U"*pad+"BUU"*(k-dense)
    require(len(result) == l and result.endswith("U"))
    return result


def leaves(word):
    value = 1
    for c in reversed(word):
        value = 2*value if c == "B" else value+1
    return value


def exact(word, d, poly):
    """Probability of the union, and probability of an isolated exact-d path."""
    @lru_cache(None)
    def rec(i, r):
        if i == len(word):
            return F(r <= 0), F(r == 0)
        x, a = rec(i+1, r-1)
        y, b = rec(i+1, r)
        if word[i] == "U":
            return x/2+y/4, a/2+b/4
        if poly:
            return x*(2-x)/2+y/2, a*(1-x)+b/2
        return x+(1-x)*y/2, a*(1-y/2)+(1-x)*b/2
    return rec(0, d)


def build(word):
    pos = 0
    def rec(i):
        nonlocal pos
        if i == len(word):
            return 1
        bit = 1 << pos
        pos += 1
        return bit, (rec(i+1) if word[i] == 'B' else 0), rec(i+1)
    return rec(0), pos


def check_small(word):
    tree, n = build(word)
    require(n+1 == leaves(word))
    cube = range(1 << n)
    dmax = len(word)
    counts = [[0]*5 for _ in range(dmax)]
    paths = []

    def visit(t, s, v):
        if t == 1:
            paths.append((s, v))
        elif t != 0:
            bit, lo, hi = t
            visit(lo, s | bit, v)
            visit(hi, s | bit, v | bit)
    visit(tree, 0, 0)

    def goal(x):
        t = tree
        while isinstance(t, tuple):
            t = t[2 if t[0] & x else 1]
        return t
    table = list(map(goal, cube))

    @lru_cache(None)
    def cd(a, e, p):
        # e is the probed set, p the realized input bits on e.
        completions = [x for x in cube if x & e == p]
        return min(s.bit_count() for s in subsets((len(cube)-1) ^ e)
                   if len({table[x] for x in completions if (x ^ a) & s == 0}) == 1)

    def try_path(t, d, a, reply):
        if isinstance(t, int):
            return t and d <= 0
        branch = 2 if a & t[0] else 1
        if try_path(t[branch], d-1, a, reply):
            return True
        return reply(t[0]) and try_path(t[3-branch], d, a, reply)

    for a in cube:
        coeff = mobius([table[x ^ a] for x in cube])
        for y in cube:
            reachable = [((~(a ^ v)) & s).bit_count()
                         for s, v in paths if ((a ^ v) & s) & ~y == 0]
            live = [(s & y).bit_count() for s, v in paths
                    if ((a ^ v) & s) & ~y == 0]
            for d, row in enumerate(counts, 1):
                probed = 0
                def reply(bit):
                    nonlocal probed
                    require(probed & bit == 0)
                    probed |= bit
                    return bool(y & bit)
                success = try_path(tree, d, a, reply)
                require(bool(success) == (max(reachable, default=0) >= d))
                if success:
                    require(table[a ^ (y & probed)] == 1)
                    require(cd(a, probed, (a ^ y) & probed) >= d)
                isolated = [j for j in live if j >= d] == [d]
                tail = sum(coeff[s] for s in subsets(y) if s.bit_count() >= d)
                require(not isolated or abs(tail) == 1)
                require(not tail or max(live, default=0) >= d)
                row[0] += int(success)
                row[1] += [j for j in reachable if j >= d] == [d]
                row[2] += max(live, default=0) >= d
                row[3] += isolated
                row[4] += abs(tail) % 2
    for d, row in enumerate(counts, 1):
        for col, experiment in ((0, False), (2, True)):
            pair = exact(word, d, experiment)
            require([x*4**n for x in pair] == row[col:col+2], (d, row))
    return dict(word=word, bits=n, samples=4**n, counts=counts)


def schedule():
    checks = 0
    for d in range(5, 81):
        for s in range(d+1, 3*d+2):
            m = min(s-1, 4*d//3)
            def mass(l):
                return F(comb(l, d)*2**d, 4**l)
            l = max(range(d, m+1), key=lambda q: (s-q)*mass(q))
            value = (s-l)*mass(l)
            part = sum(map(mass, range(d, m))) + (s-m)*mass(m)
            require(part <= 5*value)
            checks += 1
    examples = []
    for d, k in ((6, 1), (9, 4), (12, 6), (18, 8), (18, 10)):
        l = 4*d//3
        word = shape(l, k)
        expect = F(2**(k+d)*comb(l, d), 4**l)
        require(leaves(word) <= l+8*2**k)
        probabilities = []
        for poly in (False, True):
            any_path, only = exact(word, d, poly)
            require(0 < only <= expect)
            probabilities.append([int(10**9*any_path), int(10**9*only/expect)])
        examples.append(dict(d=d, splits=k, l=l, leaves=leaves(word),
                             union_and_isolated_fraction_billionths=probabilities))
    return checks, examples


def main():
    checks, examples = schedule()
    print(json.dumps(dict(small=[check_small(w) for w in ("U", "UUU", "BUU", "BBU")],
                          columns=["adaptive", "adaptive_unique", "polynomial",
                                   "polynomial_unique", "mod2_error"],
                          schedule_checks=checks, examples=examples),
                     sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
