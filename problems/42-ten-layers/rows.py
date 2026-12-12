"""Four remaining layers after independent circuits on the two rows of pairs.

The merge tests use two length-m lists, A on the odd wires, B on the even
ones (one-based physical numbering). Swaps in the proof names are one-based
RANKS, not zero-based positions. The input positions of each row are aligned
with one attainable order of a common set of m distinct keys.
"""
from itertools import combinations, permutations

from projections import apply, errors, require, read
from suffix import Formula, chain, outputs, relabel, window
from transfer import network


def identity(m):
    return tuple(range(m))


def exchanged(seq, moves):
    result = list(seq)
    for k in moves:
        result[k-1], result[k] = result[k], result[k-1]
    return tuple(result)


def thresholds(order):
    """Word j is zero on exactly the first j positions of this order."""
    words = [(1 << len(order))-1]
    for i in order:
        words.append(words[-1] ^ (1 << i))
    return words


def interleave(a, b, m=9):
    return sum(((a >> i & 1) | (b >> i & 1) << 1) << (2*i) for i in range(m))


def grid(low, high):
    m = len(low)
    require(sorted(low) == sorted(high) == list(range(m)), "not row orders")
    A, B = thresholds(low), thresholds(high)
    return {interleave(a, B[j], m) for i, a in enumerate(A) for j in range(i+1)}


def two_grids(m, moves, both):
    z = identity(m)
    p = exchanged(z, moves)
    return grid(z, z) | grid(p, p if both else z)


def separated(moves):
    """All subsets of moves having no consecutive indices."""
    for size in range(len(moves)+1):
        for group in combinations(moves, size):
            if all(x+1 < y for x, y in zip(group, group[1:])):
                yield group


def twin_cases(m):
    # Invert the relative permutation to put the smaller index first,
    # then reflect to use the left half of the range of possible starts.
    yield (1,)
    for k in range(2, (m-1)//2+1):
        remote = [i for i in range(2, m-1) if i < k-1 or i > k+2]
        for extra in separated(remote):
            yield (k, k+1) + extra


def label(m, moves):
    return str(m) + "-" + "".join(map(str, moves))


TWINS = {"T"+label(m, moves): (m, moves)
         for m in (5, 9) for moves in twin_cases(m)}
CASES = tuple(TWINS) + ("End", "StepA", "StepAB", "CountA", "CountAB")


class Tests:
    """Guarding a word means appending the negated guard to its clauses."""
    def __init__(self, m, d, words):
        self.n = 2*m
        self.order = chain(words, self.n)
        self.formula = Formula(self.n, d)
        self.count = 0
        states = relabel(words, self.order)
        for x in sorted(states, key=lambda x: (window(x, self.n)[1]-window(x, self.n)[0], x)):
            self.formula.add_word(x)
            self.count += 1

    def add(self, x, *guards):
        t = self.formula
        start = len(t.clauses)
        y = sum(((x >> i) & 1) << j for j, i in enumerate(self.order))
        t.add_word(y)
        for j in range(start, len(t.clauses)):
            t.clauses[j] += tuple(-v for v in guards)
        self.count += 1


def step(both):
    """A variation at 6, followed somewhere by a variation at 7."""
    z = thresholds(identity(9))
    x = (1 << 5) | (1 << 8)  # A has ones at 6 and 9
    fixed = two_grids(9, (6,), both) | {interleave(x, y) for y in z[:2]}
    tests = Tests(9, 4, fixed)
    flags = []
    for i, j in combinations(range(1, 9), 2):  # B has two ones outside position 1
        flag = tests.formula.var()
        flags.append(flag)
        tests.add(interleave(x, (1 << i) | (1 << j)), flag)
    tests.formula.add(*flags)
    return tests


def dual(x):
    return sum((1-(x >> i & 1)) << (8-i) for i in range(9))


def counting(both):
    """A variation at 7 and at least three possible positions for A rank 6."""
    tests = Tests(9, 4, two_grids(9, (7,), both))
    f = tests.formula
    z = thresholds(identity(9))

    def demand(x, flipped, *guards):
        def word(y):
            return interleave(dual(y), dual(x)) if flipped else interleave(x, y)

        for j in (0, 1, 3):
            tests.add(word(z[j]), *guards)
        alt = f.var()
        tests.add(word(z[2]), *guards, alt)
        tests.add(word(z[2] ^ 6), *guards, -alt)

    for flipped in (False, True):
        flags = [f.var() for _ in range(6)]
        f.add(flags[5])  # identity order
        for i, flag in enumerate(flags):
            demand(z[6] | 1 << i, flipped, flag)
        # At least three true flags, equivalently some true flag outside each pair.
        for i, j in combinations(range(6), 2):
            f.add(*(flag for h, flag in enumerate(flags) if h not in (i, j)))
        demand(z[7] ^ (3 << 6), flipped)  # alternative seventh threshold
    return tests


def instance(name):
    if name == "End":
        t = Tests(9, 4, two_grids(9, (8,), False))
    elif name in TWINS:
        m, moves = TWINS[name]
        t = Tests(m, 3 if m == 5 else 4, two_grids(m, moves, True))
    elif name in ("StepA", "StepAB"):
        t = step(name == "StepAB")
    elif name in ("CountA", "CountAB"):
        t = counting(name == "CountAB")
    else:
        raise ValueError(name)
    return t.formula, t.order, t.count


def symbol_orders(net, p):
    """Wire indices in increasing order of their values on permutation p."""
    keys = list(p)
    for row in net:
        for i, j in row:
            if keys[i] > keys[j]:
                keys[i], keys[j] = keys[j], keys[i]
    return tuple(keys.index(v) for v in range(len(p)))


def lift(m, L, H):
    rows = (tuple((2*i, 2*i+1) for i in range(m)),)
    return rows + tuple(tuple((2*i+r, 2*j+r) for r, part in enumerate(pair)
                              for i, j in part) for pair in zip(L, H))


def audit():
    for m in (3, 4, 5):
        base = read(m)
        for t in range(1, len(base)+1):
            L = base[:t]
            for H in (L, tuple(reversed(L)), ((),)*t):
                grids = set()
                for p in permutations(range(m)):
                    grids |= grid(symbol_orders(L, p), symbol_orders(H, p))
                require(grids == outputs(2*m, lift(m, L, H)), "order-grid identity")
    for m in (5, 9):
        possible = set(separated(list(range(2, m-1))))
        covered = set()
        for group in possible:
            if any(set(group) < set(v) for v in possible):
                continue
            other = tuple(m-k for k in reversed(group))
            if group > other:
                continue
            tail = network("merge"+label(m, group), 2*m, 3 if m == 5 else 4)
            for subset in separated(group):
                covered.add(subset)
                covered.add(tuple(m-k for k in reversed(subset)))
                p = exchanged(identity(m), subset)
                for x in grid(p, p):
                    require(not errors(apply(tail, [(x >> i) & 1 for i in range(2*m)])),
                            "insufficient merge witness")
        require(covered == possible, "missing independent swaps")
    q = network("twins18", 18, 11)
    desired = lift(9, read(9)[:5], read(9)[:5])
    require(all(sorted(a) == sorted(b) for a, b in zip(q[:6], desired)), "upper prefix")
    print("Two-row grids agree with direct simulation at widths 6, 8, 10. "
          "All permitted twin patterns at widths 10 and 18 have verified tails.")
