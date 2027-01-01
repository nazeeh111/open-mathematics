"""Finite checks for the phase count and the deletion cutoff. All probabilities are full-cube counts.

Run python3 -B check_phases.py. Uses exact measurements in the fit. The
separate stress runs intentionally enlarge the two pruning thresholds to
exercise both cutoffs on small instances.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import ceil
from cube_helpers import (bits, increasing, make_table, majority, predict,
                              size, subsets, PrimeCache)


def log_up(q):
    return (ceil(q) - 1).bit_length()


def phase_index(ratio, width):
    assert ratio >= 1
    return ((ratio.numerator // ratio.denominator).bit_length()-1) // width


class Cube:
    def __init__(self, n, truth, old=None, floor=Q(1, 64)):
        self.n, self.N = n, 1 << n
        self.full = self.N - 1
        self.bits = tuple(bits(self.full))
        self.labels = tuple((truth >> x) & 1 for x in range(self.N))
        self.old = old
        self.a = old if old is not None else (0,)*self.N
        self.g = tuple(f-a for f, a in zip(self.labels, self.a))
        self.floor = floor

        @cache
        def info(mask, value):
            xs = tuple(value | u for u in subsets(self.full ^ mask))
            ones = sum(self.labels[x] for x in xs)
            if old is None:
                loss = min(ones, len(xs)-ones)
            else:
                loss = sum(self.g[x]**2 for x in xs)
            mass = Q(loss, self.N) + floor*Q(len(xs), self.N)
            scores = {i: Q(sum((self.g[x]-self.g[x^i])**2 for x in xs), self.N)
                      for i in bits(self.full ^ mask)}
            return mass, scores, len(xs)-ones, ones
        self.info = info

        @cache
        def tree(mask=0, value=0):
            _, scores, zeros, ones = info(mask, value)
            if not zeros or not ones:
                return 1, int(bool(ones))
            winner, result = 1+self.N, None
            for i in scores:
                a, lo = tree(mask | i, value)
                b, hi = tree(mask | i, value | i)
                if a+b < winner:
                    winner, result = a+b, (i, lo, hi)
            return winner, result
        self.tree = tree

    def search(self, c0, tau):
        root = self.info(0, 0)[0]
        seen = {(0, 0): ()}
        active, arcs = {}, {}
        todo = [(0, 0)]
        while todo:
            mask, v = todo.pop()
            mass, scores, _, _ = self.info(mask, v)
            if mass < c0*root:
                continue
            path = seen[mask, v]
            active[mask, v] = path
            arcs[mask, v] = []
            for i, u in scores.items():
                if u < tau*mass:
                    continue
                arcs[mask, v].append(i)
                for bit in (0, i):
                    nxt = (mask | i, v | bit)
                    if nxt not in seen:
                        seen[nxt] = path + ((i, bit),)
                        todo.append(nxt)
        return active, arcs

    def verify_codes(self, c0, tau, width, cores, stats):
        active, _ = self.search(c0, tau)
        root = self.info(0, 0)[0]
        density = (1+max(map(abs, self.g))**2)/root
        k = log_up(1/c0)
        d = max(k, log_up(density), 1)
        # The popular face step is a separate counting lemma. Test the
        # encoding on arbitrary inside sets, with no promises on their sizes.
        for B in cores:
            encoded = set()
            for state, path in active.items():
                G = a = 0
                by_phase, starts = {}, {}
                for i, bit in path:
                    phase = phase_index(root/self.info(G, a)[0], width)
                    assert phase <= k // width
                    if phase not in starts:
                        M, U, _, _ = self.info(G, a)
                        starts[phase] = [j for j in U if U[j] *
                                         (1 << width) >= tau*M]
                        by_phase[phase] = ([], [])
                    start = starts[phase]
                    assert i in start
                    inside, out = by_phase[phase]
                    if B & i:
                        inside.append((i, int(bool(bit))))
                    else:
                        out.append((start.index(i), int(bool(bit))))
                    G, a = G | i, a | bit
                code = tuple((p, tuple(sorted(ins)), tuple(sorted(out)))
                             for p, (ins,out) in sorted(by_phase.items()))
                assert code not in encoded
                encoded.add(code)
                G = a = 0
                for _, ins, out in code:
                    M, U, _, _ = self.info(G, a)
                    candidates = [j for j in U if U[j]*(1 << width) >= tau*M]
                    # Decode every outside name from the same starting list.
                    all_pins = list(ins) + [(candidates[j], ans) for j,ans in out]
                    assert all(bool(B & j) for j,_ in ins)
                    for i, ans in all_pins:
                        assert not G & i
                        G |= i
                        a |= ans*i
                assert (G, a) == state
                stats["codes"] += 1
                if len(code) > 1:
                    stats["multiphase"] += 1
                if any(ins and out for _, ins, out in code):
                    stats["mixed phase"] += 1
            assert len(encoded) == len(active)
            assert len(active) <= (1 << (2*d))*(1+2*(1+k//width))**(5*d) * \
                (1 + 2*(1+k//width)*((1 << width)*self.N))**(4*k)

    def fit(self, c0, tau, base=(0,0)):
        assert self.old is None
        root = self.info(*base)[0]
        @cache
        def walk(mask, value, budget):
            M, scores, zeros, ones = self.info(mask, value)
            result = (min(zeros, ones), int(ones > zeros))
            if budget >= 2 and M >= c0*root:
                for i, u in scores.items():
                    if u < tau*M:
                        continue
                    for k in range(1,budget):
                        a, lo = walk(mask | i, value, k)
                        b, hi = walk(mask | i, value | i, budget-k)
                        if a+b < result[0]:
                            result = (a+b, (i, lo, hi))
            return result
        s = self.tree(*base)[0]
        errors, tree = walk(*base, s)
        assert size(tree) <= s
        true = sum(self.labels[x] != predict(tree,x) for x in range(self.N)
                   if x & base[0] == base[1])
        assert errors == true
        # Untruncated comparison version of (6).
        assert Q(errors, self.N) <= (self.n*tau/2+s*c0)*root
        return errors, tree

    def verify_skip(self, tau, cutoff, stats):
        s, tree = self.tree()
        # Use an independent bit per coordinate. This has exactly the same
        # path law as independent occurrence coins because the tree is fresh.
        total = 0
        for x in range(self.N):
            passed = 0
            for y in range(self.N):
                G, a, overwritten, skips = 0, 0, x, 0
                node = tree
                while not isinstance(node, int):
                    i, lo, hi = node
                    mass, U, _, _ = self.info(G,a)
                    if U[i] >= tau*mass:
                        G |= i
                        a |= x & i
                    else:
                        overwritten = (overwritten & ~i) | (y & i)
                        skips += 1
                    node = hi if overwritten & i else lo
                assert self.labels[overwritten] == node
                loss = (self.g[x]-(node-self.a[overwritten]))**2
                total += loss
                passed += int(skips > cutoff)
                stats["coin paths"] += 1
                stats["cutoff paths"] += int(skips > cutoff)
            assert Q(passed,self.N) <= Q(s,1 << (cutoff+1))
            stats["conditional tail bounds"] += 1
            if s < (1 << (cutoff+1)) and passed:
                stats["nontrivial tail bounds"] += 1
        # In (10) the truncation loss is zero for this exact fresh tree.
        assert Q(total,self.N**2) <= self.n**2*tau*self.info(0,0)[0]


def attach(oracle, c0, tau):
    def grow(t, mask, value):
        if not isinstance(t, tuple):
            return oracle.fit(c0, tau, (mask, value))[1]
        i, lo, hi = t
        return i, grow(lo, mask | i, value), grow(hi, mask | i, value | i)
    tree = 0
    history = []
    for _ in range(4):
        tree = grow(tree, 0, 0)
        loss = sum(oracle.labels[x] != predict(tree,x) for x in range(oracle.N))
        history.append((size(tree),loss))
    return history


if __name__ == "__main__":
    stats = Counter()
    for n, targets in [(3,range(256)), (4,increasing(4))]:
        for t in targets:
            for old in (None, tuple(((x % 3)-1) for x in range(1 << n))):
                q = Cube(n,t,old)
                q.verify_codes(Q(1,64), Q(1,32), 2, (0,1,3,q.full), stats)
                q.verify_skip(Q(1,2), 2, stats)
                if old is None:
                    for a,b in ((32,16),(8,4),(4,2)):
                        e,_ = q.fit(Q(1,a), Q(1,b))
                        stats["fits"] += 1
                        stats["positive loss"] += bool(e)
    n = 7
    target = make_table(n,lambda x: x == 127)
    cylinder = Cube(n,target,old=tuple(0 for _ in range(128)),floor=Q(1))
    cylinder.verify_skip(Q(1,8), 4, stats)
    cylinder.verify_skip(Q(1,8), 6, stats)
    print(dict(stats))
    teacher = PrimeCache(5, majority)
    truth = make_table(5,teacher)
    q = Cube(5,truth)
    print("Five-voter reset, leaves and errors per pass",
          attach(q,Q(1,5),Q(1,16)), "real queries", teacher.queries)
    print("Unpruned toy fit for the theorem thresholds",
          q.fit(Q(1,256*20*2),Q(1,32*22*2))[0], "errors")
