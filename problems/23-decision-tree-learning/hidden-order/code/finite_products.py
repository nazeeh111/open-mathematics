"""Finite semigroup routines for the ordered-program compiler."""
from itertools import product
from functools import reduce


class Semigroup:
    """A nonempty T with T*T=T. Adjoin a fresh identity for empty products."""

    def __init__(self, table):
        r = len(table)
        self.one = r
        self.all = tuple(range(r))
        self.table = tuple(tuple(row) + (i,) for i, row in enumerate(table)) + (tuple(range(r + 1)),)
        mul = self.mul
        assert {mul(a, b) for a, b in product(self.all, repeat=2)} == set(self.all)
        idem = tuple(a for a in self.all if mul(a, a) == a)
        # The test indexed by v accepts an interval value u iff v*u*v=v.
        # Empty tests never distinguish two letters.
        tests = [(v, frozenset(u for u in self.all if mul(mul(v, u), v) == v))
                 for v in self.all]
        self.base = [v for v, h in tests if h]
        self.h = [h for v, h in tests if h]
        self.signature = [tuple(u in h for h in self.h) for u in self.all]
        self.same = {}
        for u, sig in enumerate(self.signature):
            self.same.setdefault(sig, []).append(u)
        self.ideals = [frozenset(mul(mul(a, u), b) for a, b in product(range(r + 1), repeat=2)
                                 if mul(mul(a, u), b) in idem) for u in self.all]
        self.rect = True
        self.left, self.right, self.inside = [], [], []
        for h in self.h:
            pairs = [(u, v) for u, v in product(self.all, repeat=2) if mul(u, v) in h]
            left = frozenset(u for u, v in pairs)
            right = frozenset(v for u, v in pairs)
            if len(left) * len(right) != len(pairs):
                self.rect = False
                self.left, self.right, self.inside = [], [], []
                break
            x, y = pairs[0]
            self.left.append(left)
            self.right.append(right)
            self.inside.append(frozenset(v for v in self.all if mul(mul(x, v), y) in h))

    def mul(self, x, y):
        return self.table[x][y]

    def word(self, letters):
        return reduce(self.mul, letters, self.one)

    def relevant(self, alphabets, accept):
        """Locate relevant positions for a Cartesian product of letter sets."""
        pref = [{self.one}]
        suf = [{self.one}]
        for a in alphabets:
            pref.append({self.mul(u, v) for u in pref[-1] for v in a})
        for a in reversed(alphabets):
            suf.append({self.mul(u, v) for u in a for v in suf[-1]})
        for j, letters in enumerate(alphabets):
            for p, q in product(pref[j], suf[len(alphabets) - j - 1]):
                values = {accept(self.mul(self.mul(p, x), q)) for x in letters}
                if len(values) > 1:
                    yield j
                    break

    def multiply_rectangular(self, positions, test, exact, stats=None):
        """Coroutine. test(i,H) determines a unary predicate, exact(i) reads a T value."""
        assert self.rect and positions
        trials = [(self.ideals[c], L, B, I, H) for c, L, B, I, H
                  in zip(self.base, self.left, self.right, self.inside, self.h)]

        def profiles(indices, reverse):
            if stats is not None:
                stats['scans'] += 1
            seq = indices[::-1] if reverse else indices
            keys = [set() for _ in seq]
            for ideal, left, right, inside, _ in trials:
                outer = right if reverse else left
                for j, i in enumerate(seq):
                    if not (yield from test(i, inside if j else outer)):
                        break
                    keys[j].update(ideal)
            return keys

        def exact_interval(indices, parent_key=None):
            if len(indices) == 1:
                return (yield from exact(indices[0]))
            keys = yield from profiles(indices, False)
            key = keys[-1]
            if parent_key is not None:
                assert parent_key < key
            body = indices
            sides = [self.one, self.one]
            for side in (0, 1):
                for _ in range(len(self.all) + 1):
                    if not body:
                        return self.mul(*sides)
                    keys = yield from profiles(body, bool(side))
                    if keys[-1] != key:
                        mid = yield from exact_interval(body, key)
                        return self.mul(self.mul(sides[0], mid), sides[1])
                    k = keys.index(key)
                    if side == 0:
                        if k:
                            piece = yield from exact_interval(body[:k], key)
                            sides[0] = self.mul(sides[0], piece)
                        frontier = yield from exact(body[k])
                        sides[0] = self.mul(sides[0], frontier)
                        body = body[k + 1:]
                    else:
                        if k:
                            piece = yield from exact_interval(body[-k:], key)
                            sides[1] = self.mul(piece, sides[1])
                        frontier = yield from exact(body[-k - 1])
                        sides[1] = self.mul(frontier, sides[1])
                        body = body[:-k - 1]
            if not body:
                return self.mul(*sides)
            if stats is not None:
                stats['middle'] += 1
            sig = []
            for _, left, right, inside, h in trials:
                for j, i in enumerate(body):
                    pred = h if len(body) == 1 else (left if not j else right if j == len(body) - 1 else inside)
                    if not (yield from test(i, pred)):
                        sig.append(False)
                        break
                else:
                    sig.append(True)
            candidates = {self.mul(self.mul(sides[0], u), sides[1]) for u in self.same[tuple(sig)]}
            assert len(candidates) == 1
            return candidates.pop()
        return (yield from exact_interval(positions))
