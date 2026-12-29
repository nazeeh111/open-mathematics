"""Minimize the largest mixed derivative rank over all prefix cuts.

The input is the binary coefficient table given as a list of its one entries.
Every symbolic test is exact over the integers. The search for an order
uses the minimum-separator recursion of Nagamochi (see the paper).
"""
from collections import Counter
from itertools import combinations, permutations


class Layout:
    def __init__(self, n, family):
        self.n = n
        self.V = frozenset(range(n))
        self.H = {}
        for word in set(family):
            if len(word) != n or any(b not in (0, 1) for b in word):
                raise ValueError("Expected binary coefficient indices")
            support = [i for i, b in enumerate(word) if b]
            for i, j in combinations(support, 2):
                term = tuple(k for k in support if k != i and k != j)
                self.H.setdefault((i, j), []).append(term)
        self.known = {((), ()): True}
        self.stats = Counter()

    def nonzero(self, P, Q):
        """Test a minor with disjoint row and column sets by expansion."""
        p, q = sorted((tuple(sorted(P)), tuple(sorted(Q))))
        key = p, q
        if key in self.known:
            return self.known[key]
        assert len(p) == len(q) and set(p).isdisjoint(q)
        self.stats["minors"] += 1
        coeffs = Counter()
        for ordering in permutations(q):
            entries = [self.H.get(tuple(sorted(pair))) for pair in zip(p, ordering)]
            if not all(entries):
                continue
            sign = (-1)**sum(a > b for a, b in combinations(ordering, 2))
            acc = {(): sign}
            for entry in entries:
                nxt = Counter()
                for term in entry:
                    for old, coeff in acc.items():
                        # Multiplicities matter. This is an ordinary polynomial.
                        nxt[tuple(sorted(term + old))] += coeff
                acc = nxt
            coeffs.update(acc)
        result = any(coeffs.values())
        if coeffs and not result:
            self.stats["cancellations"] += 1
        self.known[key] = result
        return result

    def cut(self, X, cap=None):
        """Exact rank, or cap + 1 if it exceeds a supplied cap."""
        Y = self.V - X
        P, Q = (), ()
        while cap is None or len(P) <= cap:
            add = next(((i, j) for i in sorted(X.difference(P))
                        for j in sorted(Y.difference(Q))
                        if self.nonzero(P + (i,), Q + (j,))), None)
            if add is None:
                break
            i, j = add
            P, Q = P + (i,), Q + (j,)
        return len(P)

    def separator(self, S, U, cap):
        """Return a cut of minimum rank in S <= X <= U, up to cap."""
        assert S <= U <= self.V
        self.stats["separators"] += 1
        for r in range(min(cap, self.n // 2, len(U), self.n-len(S)) + 1):
            for p in combinations(sorted(U), r):
                for q in combinations(sorted((self.V-S).difference(p)), r):
                    if not self.nonzero(p, q):
                        continue
                    forbidden = (self.V-U).union(q)
                    closure = set(S).union(p)
                    todo = sorted(closure.difference(p))
                    valid = True
                    while todo and valid:
                        i = todo.pop()
                        for j in sorted(self.V.difference(closure).difference(q)):
                            if self.nonzero(p + (i,), q + (j,)):
                                if j in forbidden:
                                    valid = False
                                    break
                                closure.add(j)
                                todo.append(j)
                    if valid:
                        return r, frozenset(closure)
        return None

    def _gap(self, S, U, k):
        """Yield smaller gaps, receiving a feasible order or None for each."""
        if self.cut(S, k) > k or self.cut(U, k) > k:
            return None
        M = sorted(U - S)
        if len(M) <= 1:
            return tuple(M)
        best = self.separator(S, U, k)
        assert best is not None  # Both endpoints already qualify.
        b, C = best
        if C == S or C == U:
            for i, j in permutations(M, 2):
                local = self.separator(S | {i}, U - {j}, b)
                if local is not None:
                    C = local[1]
                    break
        if S < C < U:
            self.stats["projections"] += 1
            left = yield S, C
            if left is None:
                return None
            right = yield C, U
            if right is None:
                return None
            return left + right
        if b >= k:
            return None
        for i, j in permutations(M, 2):
            self.stats["end_pairs"] += 1
            inner = yield S | {i}, U - {j}
            if inner is not None:
                return (i,) + inner + (j,)
        return None

    def _small(self, k):
        """Optional search on the subset lattice of a small ground set.

        Stop at the first path with all ranks at most k. This is used
        only for n <= 14, with the empty and full sets as endpoints.
        """
        blocked = set()

        def extend(S):
            if S in blocked:
                return None
            if S == self.V:
                return ()
            if self.cut(S, k) <= k:
                for i in sorted(self.V - S):
                    rest = extend(S | {i})
                    if rest is not None:
                        return (i,) + rest
            blocked.add(S)
            return None
        found = extend(frozenset())
        self.stats["blocked_subsets"] += len(blocked)
        return found

    def solve(self, *, small=True):
        """Try successive integer bounds. The explicit stack stores gap calls."""
        for k in range(self.n // 2 + 1):
            if small and self.n <= 14 and 2**self.n <= (self.n + 1)**(2*k + 1):
                answer = self._small(k)
                if answer is not None:
                    return k, answer
                continue
            stack = [self._gap(frozenset(), self.V, k)]
            value = None
            while stack:
                try:
                    S, U = stack[-1].send(value)
                    stack.append(self._gap(S, U, k))
                    value = None
                except StopIteration as done:
                    stack.pop()
                    value = done.value
            if value is not None:
                return k, value
        raise AssertionError("Width floor(n/2) permits every layout")
