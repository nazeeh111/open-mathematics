"""Small exact simulations for the two low-input experiments.

The comparator is deliberately separate from the learning code. Costs
are integer base-two logarithms. High prices can be strictly below the
associated path charges. No numerical approximations are used.
"""
from argparse import ArgumentParser
from collections import Counter
from functools import cache
from itertools import islice
from json import dumps

import histories as hs
from sections import subsets
from trees import bits, demand, leaves, predict, summary
from verify import functions
from verify_partial_gates import entry
from verify_histories import nested


def layouts(table, high):
    """Independent full truth-table supports, with truth values as a bitset."""
    full = len(table)-1
    rows = {}
    for x in subsets(full ^ high):
        live = sum(i for i in bits(high) if any(
            table[x | u] != table[x | u | i] for u in subsets(high ^ i)))
        if live and not (all(table[x | u] == int(bool(u & live)) for u in subsets(high)) or
                         all(table[x | u] == int(live & u == live) for u in subsets(high))):
            return None
        rows[x] = live, sum(table[x | u] << u for u in subsets(high))
    return rows


class Shadow:
    """An adaptive tree that charges full nonchain log prices on either answer."""

    def __init__(self, table, high, salt):
        self.full, self.table, self.high = len(table)-1, table, high
        self.low = self.full ^ high
        self.price = {i: (i.bit_length()+salt) % 4 if i & self.low
                      else 1+(i.bit_length()*3+salt) % 7 for i in bits(self.full)}
        self.score = {i: max(1, self.price[i]-(salt % 3)) for i in bits(high)}
        self.ask = {}
        self.g = self.build(0, 0, salt)[0]

    def build(self, done, x, salt):
        """Return a certificate for (log v, largest high product exponent)."""
        free = self.full ^ done
        if self.table[x] == self.table[x | free]:
            self.ask[done, x] = 0, self.table[x]
            return 0, 0
        tests = list(bits(free))
        i = tests[(x.bit_count()+salt+done) % len(tests)]
        left, pl = self.build(done | i, x, salt+1)
        right, pr = self.build(done | i, x | i, salt+2)
        self.ask[done, x] = i, int(right > left)
        peak = max(pl, pr) + (self.price[i] if i & self.high else 0)
        # This upper bound is valid on every path, including gratuitous tests.
        m = (max(left, right)+self.price[i] if self.price[i]
             else max(left, right)+int(left == right))
        return max(1, m, peak), peak

    def score_of(self, mask):
        return sum(self.score[i] for i in bits(mask))


class Trial:
    """One simulated experiment. Share all queried low answers across runs."""

    def __init__(self, T, low_word, stats):
        self.T, self.word, self.stats = T, low_word, stats
        self.record = self.units = 0

    def run(self, high_word, *, need=0, limit=None):
        """Drop paths missing need. Stop before an unaffordable whole call."""
        T = self.T

        @cache
        def possible(done, x):
            if need & done == need:
                return True
            i = T.ask[done, x][0]
            if not i:
                return False
            if i & T.high:
                return possible(done | i, x | (high_word & i))
            return possible(done | i, x) or possible(done | i, x | i)

        done = x = paid = 0
        while True:
            if need and not possible(done, x):
                self.stats['pruned'] += 1
                return None
            i, b = T.ask[done, x]
            if not i:
                if need:
                    demand(need & done == need, 'lost required visit')
                return done & T.high, b
            if i & T.low:
                cost = T.price[i] or int(bool(self.word & i) != b)
                if limit is not None and T.price[i] and paid+cost > limit:
                    self.stats['avoided'] += 1
                    return None
                paid += cost
                if not self.record & i:
                    self.units += cost
                    self.record |= i
                if limit is not None and paid > limit:
                    self.stats['overshot'] += 1
                    return None
                answer = self.word & i
            else:
                answer = high_word & i
            done |= i
            x |= answer

    def delta(self, support, outside):
        total = 0
        for y in subsets(support):
            got = self.run(outside | y, need=support)
            if got is not None:
                total += (-1)**y.bit_count()*got[1]
        return total

    def gap(self, q, r):
        T = self.T
        if q >= T.g:
            return True
        for word in (0, T.high):
            got = self.run(word, limit=q+1)
            if got is None:
                continue
            mask = sum(i for i in bits(got[0]) if T.score[i] > q)
            if mask.bit_count() > r or T.score_of(mask) < T.g-(r+1)*q:
                continue
            if not mask or self.delta(mask, 0) or self.delta(mask, T.high ^ mask):
                return True
        return False

    def same(self, upper):
        T = self.T
        mask, row = upper
        if not mask:
            return not row or bool(self.run(0)[1])
        if not self.delta(mask, 0) or not self.delta(mask, T.high ^ mask):
            return False
        if mask.bit_count() == 1:
            return True
        self.stats['distinctions'] += 1
        conjunction = False
        for i in bits(mask):
            got = self.run(mask ^ i, need=mask)
            if got is not None and not got[1]:
                conjunction = True
        if mask.bit_count() % 2:
            self.stats['odd'] += 1
        return conjunction == (not row & (1 << (mask & -mask)))

    def compatible(self, x):
        return not (x ^ self.word) & self.record


def compare(T, rows, stats):
    """Check each conclusion on the entire cylinder of observed low replies."""
    r = max(2, max(mask.bit_count() for mask, _ in rows.values()))
    for x in rows:
        for q in range(1, T.g+1):
            test = Trial(T, x, stats)
            result = test.gap(q, r)
            demand(test.units <= hs.experiment(r)*q, 'gap cost')
            stats['gaps'] += 1
            for z, (mask, _) in rows.items():
                if test.compatible(z):
                    weight = T.score_of(mask)
                    demand((weight >= T.g-(r+1)*q) if result else
                           (weight < T.g-q), 'invalid exclusion')
                    stats['compatible_gap'] += 1

        for fixed in subsets(T.low):
            upper = rows[x | (T.low ^ fixed)]
            # Least integer q giving the identification precondition.
            choices = {z: f for z, f in rows.items() if not (x ^ z) & fixed}
            lightest = min(T.score_of(mask) for mask, _ in choices.values())
            q = max(1, (T.g-lightest+r)//(r+1))
            test = Trial(T, x, stats)
            test.record = fixed
            yes = test.same(upper)
            demand(test.units <= hs.experiment(r)*q, 'identity cost')
            stats['comparisons'] += 1
            for z, value in choices.items():
                if test.compatible(z):
                    demand(yes == (value == upper), 'wrong identity')
                    stats['compatible_comparison'] += 1


def sweep(n, start, stop):
    full = (1 << n)-1
    stats = Counter(n=n)
    for j, raw in enumerate(islice(functions(n), start, stop), start):
        table, pair = entry(n, raw)
        if hs.sn.union(pair[1]) != full:
            continue
        for high in range(1, full+1):
            rows = layouts(table, high)
            # Use every non-high index as low data for this menu check.
            menus = hs.menus(pair, {0: full}, high)
            demand((rows is None) == (menus is None), 'section shape')
            if rows is None:
                stats['rejected'] += 1
                continue
            for x, (mask, truth) in rows.items():
                live, bit = menus[0][1][x]
                demand(mask == live and all(
                    (bit if not mask else (bool(y & live) if bit else y & live == live))
                    == bool(truth & (1 << y)) for y in subsets(high)), 'menu table')
            compare(Shadow(table, high, j+high), rows, stats)
            stats['plans'] += 1
    if n == 4 and start == 0 and stop is None:
        demand(min(stats[k] for k in ('distinctions', 'odd', 'avoided', 'overshot',
                                      'pruned', 'rejected')) > 0, 'empty branch')
    print(dumps(stats, sort_keys=True), flush=True)


def local():
    """Run the selected programs with intentionally short local allowances."""
    n = 11
    f = nested(2)
    full = (1 << n)-1
    pair = hs.recover(n, 20, f)
    for d in range(1, n+1):
        stats = Counter()
        p = hs.plan(pair, full, 3, 1, 5, d, stats)
        tree = hs.write(p, full, d, stats)
        demand(summary(tree) == (stats['leaves'], stats['depth']), 'count')
        wrong = sum(predict(tree, x) != f(x) for x in range(1 << n))
        possible = 0
        for used, lo, ans in leaves(tree):
            if not f(lo) == f(lo | (full ^ used)) == ans:
                demand(not ans and used.bit_count() == d, 'early error')
                possible += 1
        demand(possible <= stats['cutoffs'] and wrong <= possible << (n-d), 'mass')
        demand(stats['max_charge'] <= p.fee, 'discount')
        print(dumps(dict(allowance=d, leaves=stats['leaves'], cutoffs=stats['cutoffs'],
                         errors=wrong, fee=p.fee), sort_keys=True), flush=True)
    demand(not wrong and not stats['cutoffs'], 'full allowance')


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('--only', type=int, default=4)
    p.add_argument('--start', type=int, default=0)
    p.add_argument('--stop', type=int)
    p.add_argument('--local', action='store_true')
    a = p.parse_args()
    if a.local:
        local()
    else:
        sweep(a.only, a.start, a.stop)
