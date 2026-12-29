#!/usr/bin/env python3
"""Check the law on all involution pairs by weighted interpolation.

Run after make_pc_checks.py. This calculation uses scalar normal forms
and integers for binary vectors. It does not read any polynomial
certificate. The leading-layer split and weight argument are explained
in the manuscript and in the cited Math Killer report (422bd534).
"""
from argparse import ArgumentParser
from collections import defaultdict
from functools import lru_cache
from pathlib import Path
from make_pc_checks import Checks, HERE, LIMITS, MASK, LOW_MASK, N, bits, require


def supports(w, cap=9, start=0, value=0):
    """All monomials with at most one mark, in ascending variable order."""
    yield value
    for i in range(start, len(w)):
        if w[i] > cap:
            break
        yield from supports(w, cap-w[i], max(i+1, 4), value | MASK[i])


def subsets(x):
    """Proper subsets including the empty set for x nonempty."""
    if x:
        s = (x-1) & x
        while s:
            yield s
            s = (s-1) & x
        yield 0


def insert(basis, v):
    while v:
        i = v.bit_length()-1
        if i not in basis:
            basis[i] = v
            break
        v ^= basis[i]


def reduce_map(basis, n):
    """Expansion of each monomial in the free columns of the triangular system."""
    out = []
    for i in range(n):
        if i not in basis:
            out.append(1 << i)
            continue
        row = 0
        for j in bits(basis[i] ^ (1 << i)):
            row ^= out[j]
        out.append(row)
    return out


def substitute(rows, mapping):
    """A row key is unchanged. Its polynomial argument becomes the next row key."""
    converted = defaultdict(dict)
    for j, polynomial in rows.items():
        for k, scalar in polynomial.items():
            if not scalar:
                continue
            for i in bits(mapping[k]):
                row = converted[i]
                row[j] = row.get(j, 0) ^ scalar
    return {i: {j: v for j, v in row.items() if v} for i, row in converted.items() if any(row.values())}


class PolynomialCheck:
    def __init__(self, tests):
        self.group = tests
        self.w = tests.w
        self.v = sorted(supports(self.w), key=lambda u: (self.cost(u), u))
        self.order = [self.cost(u) for u in self.v]
        self.index = {u: i for i, u in enumerate(self.v)}
        self.equations = {}

    def cost(self, mask):
        return sum(self.w[i] for i in bits(mask))

    @lru_cache(maxsize=65536)
    def action(self, v, i, level):
        # Conjugate the suffix v by letter i. High letters commute
        # with one another, so a whole high block costs one XOR.
        low = v & LOW_MASK
        high = v ^ low
        active = high & ((1 << LIMITS[level+1-self.w[i]])-1)
        cutoff = (1 << LIMITS[level+1])-1
        for j in bits(active):
            high ^= self.group.tail.get((j, i), 0) & cutoff
        result = [high] if high else []
        result.extend(reversed([self.group.wing(i, j) & cutoff for j in bits(low)]))
        return tuple(result)

    def word(self, letters, level=10):
        # Fixed ordered factors. All corrections raise weight, and
        # a lower letter moves strictly to the left at its insertion.
        bound = (1 << LIMITS[level+1])-1
        todo = list(reversed(letters))
        x = 0
        while todo:
            y = todo.pop() & bound
            while y & LOW_MASK and x:
                t = y & -y
                i = t.bit_length()-1
                a = x & ((t << 1)-1)
                v = x ^ a
                x = a ^ t
                y ^= t
                if v:
                    if y:
                        todo.append(y)
                    todo.extend(self.action(v, i, level))
                    y = 0
            x ^= y
        return x

    def square(self, x):
        return self.word([x, x])

    def leading(self):
        cases = []
        for d in (1, 2, 3):
            low, high = LIMITS[d], LIMITS[d+1]
            prefix = (1 << high)-1
            cut = (1 << LIMITS[2*d+1])-1
            initial = len(cases)
            for top in range(1 << low, 1 << high, 1 << low):
                # In the quotient through weight 2d the only corrections
                # are central, and every included pair crosses once.
                test = 0
                for j in bits(top):
                    for i in bits(top & (MASK[j]-1)):
                        test ^= self.group.tail.get((j, i), 0)
                if not test & cut:
                    cases.append((prefix, top))
            print(f"Weight {d} has {len(cases) - initial} possible nonempty starts")
        require(cases[:4] == [(15, j) for j in (1, 2, 4, 8)] and
                all(mask != 15 for mask, _ in cases[4:]), "mark sparsity failure")
        cases.append(((1 << LIMITS[4])-1, 0))
        return cases

    def relations(self):
        polynomials = [[] for _ in range(N)]
        values = {}
        limit = (1 << LIMITS[10])-1
        for m in self.v:
            z = self.square(m) & limit
            for t in subsets(m):
                z ^= values[t]
            values[m] = z
            for i in bits(z):
                require(self.cost(m) <= self.w[i], "square weight mismatch")
                polynomials[i].append(m)
        for i, polynomial in enumerate(polynomials):
            if not polynomial:
                continue
            for m in supports(self.w, 9-self.w[i]):
                v = 0
                for t in polynomial:
                    u = m | t
                    if (u & 15).bit_count() <= 1:
                        v ^= 1 << self.index[u]
                insert(self.equations, v)
        print(f"{len(self.v)} monomials and {len(self.equations)} independent square constraints")

    def commutator_square(self, x, y):
        # If the first weights are a,b, the commutator starts at d=a+b.
        # Letters above weight 10-d commute with it and have square one.
        d = self.w[(x & -x).bit_length()-1] + self.w[(y & -y).bit_length()-1]
        if d >= 6:
            return 0
        level = 10-d
        left, right = self.word((y, x), level), self.word((x, y), level)
        # Solve (yx)c = xy from low to high. Multiplying by a single
        # differing bit changes no lower bit. When only the high
        # elementary abelian suffix differs, append the entire XOR.
        c = 0
        diff = left ^ right
        while diff & LOW_MASK:
            t = diff & -diff
            c |= t
            left = self.word((left, t), level)
            diff = left ^ right
            require(not diff & (2*t-1), "quotient step changed the prefix")
        c |= diff
        require(c & ((1 << LIMITS[d])-1) == 0, "commutator weight mismatch")
        if not c & LOW_MASK:
            return 0
        return self.square(c)

    def pair_coefficients(self):
        proper = [tuple(self.index[t] for t in subsets(x) if t) for x in self.v]
        rows = {}
        count = 0
        for i in range(1, len(self.v)):
            x = self.v[i]
            row = {}
            for j in range(1, len(self.v)):
                if self.order[i] + self.order[j] > 10:
                    break
                count += 1
                y = self.v[j]
                z = self.commutator_square(x, y)
                for q in proper[j]:
                    z ^= row.get(q, 0)
                for p in proper[i]:
                    r = rows[p]
                    z ^= r.get(j, 0)
                    for q in proper[j]:
                        z ^= r.get(q, 0)
                if z:
                    row[j] = z
            rows[i] = row
        print(f"{count} nonempty test pairs and {sum(map(len, rows.values()))} coefficient vectors")
        return rows

    def branch(self, mask, value, rows):
        # Fix all bits in mask. A zero factor kills its entire monomial.
        substitution = [(0 if x & mask & ~value else 1 << self.index[x & ~mask]) for x in self.v]
        basis = {}
        for eq in self.equations.values():
            v = 0
            for j in bits(eq):
                v ^= substitution[j]
            insert(basis, v)
        free = reduce_map(basis, len(self.v))
        mapping = [free[u.bit_length()-1] if u else 0 for u in substitution]
        return substitute(rows, mapping)

    def check(self):
        cases = self.leading()
        self.relations()
        raw = self.pair_coefficients()
        free = reduce_map(self.equations, len(self.v))
        residue = substitute(substitute(raw, free), free)
        print(f"{sum(map(len, residue.values()))} residual coefficient vectors")
        half = defaultdict(dict)
        for i, row in residue.items():
            for j, value in row.items():
                require(residue.get(j, {}).get(i) == value, "asymmetric residual")
                require((self.order[i] == 7) != (self.order[j] == 7), "unexpected degree")
                if self.order[j] == 7:
                    half[i][j] = value
        for mask, value in cases:
            require(not self.branch(mask, value, half), f"nonzero branch {mask}:{value}")
        print(f"All {len(cases)} branches give zero")
        # A spurious constant term cannot vanish on involution pairs, since
        # the identity pair is a legitimate input.
        mutant = {i: row.copy() for i, row in half.items()}
        mutant.setdefault(0, {})[0] = 1
        require(bool(self.branch(*cases[-1], mutant)), "mutation accepted")
        print("Nonzero constant mutation rejected")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--table", type=Path, default=HERE/"pc-table.txt")
    args = parser.parse_args()
    PolynomialCheck(Checks(args.table)).check()
