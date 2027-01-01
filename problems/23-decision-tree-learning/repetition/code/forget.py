"""Exact learning of an increasing Boolean function from membership queries.

Words and sets are nonnegative integer masks. A face (ones, zeros) fixes
disjoint sets of coordinates to 1 and 0. A test is a one-bit mask.
Only _Cache._ask calls the oracle. No hidden tree or size bound is supplied.
"""
from __future__ import annotations

from collections.abc import Callable, Iterator
from itertools import combinations
from math import comb
from typing import NamedTuple

Face = tuple[int, int]
Tree = int | tuple[int, "Tree", "Tree"]
Seeds = dict[int, tuple[Face, ...]]
ROOT = (0, 0)


def evaluate(tree: Tree, x: int) -> int:
    """Evaluate a returned tree at the word x."""
    while isinstance(tree, tuple):
        bit, low, high = tree
        tree = high if x & bit else low
    return tree


def _bits(mask: int) -> Iterator[int]:
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def _subsets(mask: int, limit: int) -> Iterator[int]:
    yield 0
    if limit > 0:
        bits = tuple(_bits(mask))
        for size in range(1, min(len(bits), limit) + 1):
            for group in combinations(bits, size):
                yield sum(group)


def _patterns(mask: int, limit: int) -> Iterator[Face]:
    """All partial assignments on at most limit coordinates of mask."""
    for fixed in _subsets(mask, limit):
        ones = fixed
        while True:
            yield ones, fixed ^ ones
            if not ones:
                break
            ones = (ones - 1) & fixed


class _Restart(Exception):
    """A new prime invalidates the current seed calculation."""


class _Cache:
    def __init__(self, oracle: Callable[[int], int], n: int):
        self.oracle = oracle
        self.full = (1 << n) - 1
        self.positive: list[int] = []
        self.negative: list[int] = []
        self.asked: dict[int, int] = {}
        self.covered: dict[int, int] = {}
        self.checked: dict[Face, int | None] = {}
        self.flip_pairs = 0

    def _ask(self, x: int) -> int:
        # A raw answer from minimization alone cannot certify a seen edge.
        if x not in self.asked:
            label = self.oracle(x)
            if type(label) not in (bool, int) or label not in (0, 1):
                raise ValueError("membership answers must be Boolean")
            self.asked[x] = int(label)
        return self.asked[x]

    def lookup(self, x: int) -> int:
        if x in self.covered:
            return self.covered[x]
        for row in self.positive:
            if row & x == row:
                self.covered[x] = 1
                return 1
        for row in self.negative:
            if not row & x:
                self.covered[x] = 0
                return 0

        # Move towards the unfavorable extreme. Monotonicity ensures
        # a coordinate that failed deletion stays necessary.
        label = self._ask(x)
        for bit in _bits(x if label else self.full ^ x):
            if self._ask(x ^ bit) == label:
                x ^= bit
        if label:
            self.positive.append(x)
        else:
            self.negative.append(self.full ^ x)
        raise _Restart

    def precheck(self, face: Face) -> int | None:
        """Certify a constant or a changing edge and all its single-pin flips."""
        # Completed checks remain valid under every enlargement of the cache.
        if face in self.checked:
            return self.checked[face]
        ones, zeros = face
        low, high = ones, self.full ^ zeros
        a, b = self.lookup(low), self.lookup(high)
        if a == b:
            self.checked[face] = a
            return a

        x = low
        for bit in _bits(low ^ high):
            y = x | bit
            if self.lookup(y) != a:
                for pin in _bits(ones | zeros):
                    self.lookup(x ^ pin)
                    self.lookup(y ^ pin)
                    self.flip_pairs += 1
                self.checked[face] = None
                return None
            x = y
        raise AssertionError("unequal extrema require a changing edge")


def _edges(cache: _Cache) -> dict[int, list[Face]]:
    """Subcubes of seen j-edges, represented with j free."""
    cubes: dict[int, list[Face]] = {}
    for p in cache.positive:
        for q in cache.negative:
            j = p & q
            if j and not j & (j - 1):
                cubes.setdefault(j, []).append((p ^ j, q ^ j))
    return cubes


def _mandatory(cubes: list[Face], pins: Face) -> Face | None:
    """Intersect the pin sets of all nonempty subcubes restricted by pins."""
    ones, zeros = pins
    common = None
    for a, b in cubes:
        if a & zeros or b & ones:
            continue
        if common is None:
            common = ones | a, zeros | b
        else:
            common = common[0] & (ones | a), common[1] & (zeros | b)
        if common == pins:
            break
    return common


def _seeds(cache: _Cache, g: int) -> Seeds:
    seeds = {}
    for j, cubes in _edges(cache).items():
        found = set()
        for pins in _patterns(cache.full ^ j, g):
            seed = _mandatory(cubes, pins)
            if seed is not None:
                found.add(seed)
        seeds[j] = tuple(sorted(found))
    return seeds


def _table(cache: _Cache, g: int) -> tuple[Seeds, dict[Face, int | None]]:
    """Build and precheck all seed extensions for a single frozen cache."""
    label = cache.precheck(ROOT)
    if label is not None:
        return {}, {ROOT: label}
    seeds = _seeds(cache, g)
    starts = {ROOT}
    for group in seeds.values():
        starts.update(group)
    labels = {}
    for a, b in sorted(starts):
        for c, d in _patterns(cache.full ^ (a | b), 2 * g + 3):
            face = a | c, b | d
            if face not in labels:
                labels[face] = cache.precheck(face)
    return seeds, labels


class _Move(NamedTuple):
    """All continuations for one test j and one ordered list of comparisons.

    The failure indices are successive low/high pairs for j. Each success
    option gives two indices, the retained pins Y outside the seed, and the
    old pins discarded on success. All Y choices share the failure indices.
    """
    j: int
    tests: tuple[int, ...]
    expected: int
    failures: tuple[int, ...]
    options: tuple[tuple[int, int, int, int], ...]


def _moves(face: Face, full: int, g: int, seeds: Seeds,
           index: dict[Face, int]) -> Iterator[_Move]:
    ones, zeros = face
    fixed = ones | zeros
    free = full ^ fixed

    for j in _bits(free):
        lo = index.get((ones, zeros | j))
        hi = index.get((ones | j, zeros))
        if lo is not None and hi is not None:
            yield _Move(j, (), 0, (), ((lo, hi, 0, 0),))

    for j in _bits(free):
        for a, b in seeds.get(j, ()):
            if a & zeros or b & ones:
                # A known conflict uses the direct move already considered.
                continue
            tests = tuple(_bits((a | b) & free))
            failures = []
            for y in tests:
                # Retain F and the failed answer, dropping every earlier
                # successful comparison since leaving F.
                u, v = ones | (y & b), zeros | (y & a)
                lo = index.get((u, v | j))
                hi = index.get((u | j, v))
                if lo is None or hi is None:
                    break
                failures.extend((lo, hi))
            else:
                options = []
                # Pins of Y already in the seed do not change the union.
                outside = fixed & ~(a | b)
                for keep in _subsets(outside, g):
                    drop = outside ^ keep
                    if not tests and not drop:
                        continue  # the same direct move
                    u, v = a | (ones & keep), b | (zeros & keep)
                    lo = index.get((u, v | j))
                    hi = index.get((u | j, v))
                    if lo is not None and hi is not None:
                        options.append((lo, hi, keep, drop))
                if options:
                    yield _Move(j, tests, a, tuple(failures), tuple(options))


class _Plan(NamedTuple):
    """One choice and pointers into a previous stage. A leaf stores its label."""
    cost: int
    bit: int
    children: tuple[_Plan, ...] = ()
    tests: tuple[int, ...] = ()
    expected: int = 0
    keep: int = 0
    drop: int = 0


def _advance(moves: tuple[_Move, ...], previous: list[_Plan | None],
             best: _Plan | None) -> _Plan | None:
    """Minimize the total number of leaf occurrences, counting every reuse."""
    for move in moves:
        if best is not None and len(move.failures) + 2 >= best.cost:
            continue
        cost = 0
        for idx in move.failures:
            child = previous[idx]
            if child is None:
                break
            cost += child.cost
        else:
            for lo, hi, keep, drop in move.options:
                low, high = previous[lo], previous[hi]
                if low is None or high is None:
                    continue
                total = cost + low.cost + high.cost
                if best is None or total < best.cost:
                    children = tuple(previous[i] for i in move.failures) + (low, high)
                    best = _Plan(total, move.j, children, move.tests,
                                 move.expected, keep, drop)
    return best


def _solve(n: int, g: int, seeds: Seeds,
           labels: dict[Face, int | None]) -> _Plan | None:
    """At most n stages. No nonconstant face is available at stage zero."""
    index = {face: i for i, face in enumerate(labels)}
    full = (1 << n) - 1
    # On a complete table, prune repeated tests from any candidate tree.
    # Its remaining paths use at most n direct moves and every required
    # face exists. Thus direct moves alone attain the same root minimum.
    if len(labels) == 3**n:
        seeds = {}
    graph = [(index[f], tuple(_moves(f, full, g, seeds, index)))
             for f, label in labels.items() if label is None]
    previous = [None if b is None else _Plan(1, b) for b in labels.values()]
    for _ in range(n):
        layer = previous.copy()
        changed = False
        for i, moves in graph:
            if previous[i] is not None and previous[i].cost == 2:
                continue
            layer[i] = _advance(moves, previous, previous[i])
            changed |= layer[i] is not previous[i]
        previous = layer
        if not changed:
            break
    return previous[index[ROOT]]


def _limit(n: int, g: int) -> int:
    """Leaf bound from the raw stop node and the annotated spent ancestors."""
    return (2 * n * (1 << g) + 1) * sum(
        comb(n, a) * (n + 1)**a for a in range(min(g + 1, n) + 1))


def _expand(root: _Plan, counts: dict[str, int]) -> Tree:
    """Postorder expansion into a separate subtree at every occurrence."""
    counts.update(comparisons=0, dropped=0, retained=0, early_drops=0)
    todo = [(root, False)]
    built = []
    while todo:
        plan, returning = todo.pop()
        if not plan.children:
            built.append(plan.bit)
        elif not returning:
            counts["comparisons"] += bool(plan.tests)
            counts["dropped"] += bool(plan.drop)
            counts["retained"] += bool(plan.keep)
            counts["early_drops"] += len(plan.tests) > 1
            todo.append((plan, True))
            todo.extend((child, False) for child in reversed(plan.children))
        else:
            # The final pair belongs to the all-agree branch.
            high, low = built.pop(), built.pop()
            tree = (plan.bit, low, high)
            for y in reversed(plan.tests):
                high, low = built.pop(), built.pop()
                failure = (plan.bit, low, high)
                tree = (y, failure, tree) if y & plan.expected else (y, tree, failure)
            built.append(tree)
    return built.pop()


def _fresh(tree: Tree, counts: dict[str, int]) -> Tree:
    """Prune repeated tests using the actual answers along each output path."""
    counts["leaves"] = 0
    todo = [(tree, 0, 0)]
    built = []
    while todo:
        node, ones, zeros = todo.pop()
        if node is None:  # combine the next two completed subtrees
            high, low = built.pop(), built.pop()
            built.append((ones, low, high))
        elif isinstance(node, int):
            counts["leaves"] += 1
            built.append(node)
        else:
            bit, low, high = node
            if bit & (ones | zeros):
                todo.append((high if bit & ones else low, ones, zeros))
            else:
                todo.append((None, bit, 0))
                todo.append((high, ones | bit, zeros))
                todo.append((low, ones, zeros | bit))
    return built.pop()


def learn(oracle: Callable[[int], int], n: int, *,
          stats: dict[str, int] | None = None) -> Tree:
    """Return an explicit exact tree. The only promise is monotonicity.

    Try g = 0, 1, ... without a size, depth, or repetition parameter.
    Optional stats receives counts including the winning g, calls to oracle,
    leaf cost before pruning and actual leaves after pruning.
    """
    if type(n) is not int or n < 0:
        raise ValueError("n must be a nonnegative integer")
    cache = _Cache(oracle, n)
    for g in range(n + 1):
        while True:
            try:
                seeds, labels = _table(cache, g)
                break
            except _Restart:
                continue
        plan = _solve(n, g, seeds, labels)
        cap = _limit(n, g)
        if plan is None or plan.cost > cap:
            continue
        counts = dict(g=g, queries=len(cache.asked), faces=len(labels),
                      primes=len(cache.positive) + len(cache.negative),
                      flip_pairs=cache.flip_pairs, cost=plan.cost, cap=cap)
        tree = _fresh(_expand(plan, counts), counts)
        if stats is not None:
            stats.update(counts)
        return tree
    raise AssertionError("the final trial contains every face")
