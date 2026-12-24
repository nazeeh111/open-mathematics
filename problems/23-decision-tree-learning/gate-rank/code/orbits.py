"""Recover an increasing gate in time singly exponential in its number of classes.

Supports are integer masks. Positive and negative primes contain the coordinates
to fix to one and zero respectively. The sets are stored explicitly, including
every member of every orbit. A partial catalogue can certify nonsymmetry.
"""
from dataclasses import dataclass
from itertools import product

from trees import bits, demand


def partition(n, families):
    """Equivalence classes of the transpositions preserving every family."""
    groups = []
    for j in bits((1 << n)-1):
        for k, group in enumerate(groups):
            i = group & -group
            if all((m ^ i ^ j) in fam for fam in families for m in fam
                   if bool(m & i) != bool(m & j)):
                groups[k] |= j
                break
        else:
            groups.append(j)
    return tuple(groups)


def uncovered(groups, pos, neg, size):
    """A row not covered by either side, or None. No calls to the oracle.

    Each supplied family must be closed under all permutations in each
    group. Opposite patterns cannot cover the same assignment. Each orbit
    must have at most size members. Search only a bounded product of counts.
    """
    widths = [g.bit_count() for g in groups]
    limit = max(widths, default=1)*size**2
    interiors = []
    for g in groups:
        y = 0
        v = []
        for i in bits(g):
            y |= i
            if y != g:
                v.append(y)
        interiors.append(v)
    for status in product(range(3), repeat=len(groups)):
        fixed, cost, pools = 0, 1, []
        for j, flag in enumerate(status):
            if flag == 1:
                fixed |= groups[j]
            elif flag == 2:
                cost *= widths[j]
                if widths[j] == 1 or cost > limit:
                    break
                pools.append(interiors[j])
        else:
            for pieces in product(*pools):
                x = fixed | sum(pieces)
                if not any(x & m == m for m in pos) and not any(x & m == 0 for m in neg):
                    return x
    return None


def minima(terms):
    """Drop supersets, without enumerating subsets of any term."""
    out = []
    for m in sorted(set(terms), key=lambda t: (t.bit_count(), t)):
        if not any(m & t == t for t in out):
            out.append(m)
    return tuple(out)


@dataclass(frozen=True, slots=True)
class OrbitGate:
    pos: tuple
    neg: tuple
    groups: tuple

    def __call__(self, x):
        return int(any(x & m == m for m in self.pos))

    def patterns(self, label):
        return self.pos if label else self.neg

    def reduced(self, children):
        """Restrict, eliminate unused arguments, and reindex both prime sets."""
        ones = sum(1 << j for j, h in enumerate(children) if h is True)
        zeros = sum(1 << j for j, h in enumerate(children) if h is False)
        pos = minima(m & ~ones for m in self.pos if not m & zeros)
        neg = minima(m & ~zeros for m in self.neg if not m & ones)
        used = 0
        for m in pos:
            used |= m
        if used == (1 << len(children))-1:
            return children, self
        flags = tuple(bits(used))

        def shrink(family):
            return tuple(sum(1 << j for j, i in enumerate(flags) if i & m) for m in family)

        p, q = shrink(pos), shrink(neg)
        return (tuple(children[i.bit_length()-1] for i in flags),
                OrbitGate(p, q, partition(len(flags), (set(p), set(q)))))

    def residual(self, zeros, ones):
        """The forced value if constant, and mask of essential free slots."""
        if any(not m & zeros and not m & ~ones for m in self.pos):
            return 1, 0
        if any(m & zeros == m for m in self.neg):
            return 0, 0
        terms = minima(m & ~ones for m in self.pos if not m & zeros)
        used = 0
        for m in terms:
            used |= m
        demand(used, 'uncertified constant gate')
        return None, used


def recover(n, size, budget, ask, stats=None):
    """Recover the gate or exhibit too many classes for the current budget.

    All calls to ask are made on actual rows of this section. A failed trial
    can stop early. Its calls still have a polynomial bound independent of
    the budget.
    """
    full = (1 << n)-1
    neg, pos = fams = set(), set()
    tried = set(), set()
    while True:
        groups = partition(n, fams)
        if len(groups) > budget:
            return None
        x = uncovered(groups, pos, neg, size)
        if x is None:
            return OrbitGate(tuple(sorted(pos)), tuple(sorted(neg)), groups)
        label = int(ask(x))
        target, checked = fams[label], tried[label]
        mask = x if label else full ^ x

        def forces(m):
            return ask(m if label else full ^ m) == label

        for i in bits(mask):
            if forces(mask ^ i):
                mask ^= i
        demand(mask not in target, 'no new prime')
        target.add(mask)
        if stats is not None:
            stats['holes'] = stats.get('holes', 0) + 1

        # Close under all swaps that really give primes. Some can be
        # successful even if the transposition is not a gate symmetry.
        stack = [mask]
        while stack:
            m = stack.pop()
            for i in bits(m):
                for j in bits(full ^ m):
                    y = m ^ i ^ j
                    if y in target or y in checked:
                        continue
                    checked.add(y)
                    if forces(y) and all(not forces(y ^ bit) for bit in bits(y)):
                        target.add(y)
                        stack.append(y)
                        if stats is not None:
                            stats['exchanges'] = stats.get('exchanges', 0) + 1
        demand(len(neg) + len(pos) <= size, 'section exceeds supplied leaf bound')
