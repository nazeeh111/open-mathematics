"""Exact adaptive certificates and integer Taylor tails on small cubes."""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import comb
import json


def require(test, details=None):
    if not test:
        raise ArithmeticError(details)


def subsets(x):
    y = x
    while True:
        yield y
        if not y:
            break
        y = (y-1) & x


def mobius(values):
    out = list(values)
    for i in range((len(out)-1).bit_length()):
        bit = 1 << i
        for t in range(len(out)):
            if t & bit:
                out[t] -= out[t-bit]
    return out


def law(length, d):
    return Fraction(sum(comb(length, j)*2**j for j in range(d, length+1)),
                    4**length)


def min_paths(table, n):
    """Return (tested positions, required ones, label) for every leaf."""
    @lru_cache(None)
    def solve(s, v):
        labels = {table[x] for x in range(1 << n) if x & s == v}
        if len(labels) == 1:
            return ((s, v, min(labels)),)
        return min((solve(s | (1 << i), v) +
                    solve(s | (1 << i), v | (1 << i))
                    for i in range(n) if not s & (1 << i)), key=len)
    return solve(0, 0)


def check_table(code, n):
    cube = range(1 << n)
    table = [(code >> i) & 1 for i in cube]
    paths = min_paths(table, n)
    # Directly enumerate all zero certificates, independent of the tree.
    constant = {(s, v): len({table[x] for x in cube if x & s == v}) == 1
                for s in cube for v in subsets(s)}
    worst, errors, isolated, high = [0]*(n+1), [[0]*(n+1) for _ in range(4)], 0, 0
    num_sparse = [0]*(n+1)
    samples = 4**n
    for a in cube:
        values = [table[a ^ y] for y in cube]
        coeff = mobius(values)
        for d in range(1, n+1):
            num_sparse[d] += sum(t.bit_count() < d and v != 0
                                 for t, v in enumerate(coeff))
        for y in cube:
            # Max over every prefix set of assigned bits with this same table.
            cap = 0
            for e in cube:
                x = a ^ (e & y)
                best = min(p.bit_count() for p in subsets((len(cube)-1) ^ e)
                           if constant[e | p, x & (e | p)])
                cap = max(cap, best)
            reach, tail = [], []
            for s, v, label in paths:
                wrong = s & (a ^ v)
                if wrong & ~y == 0:
                    reach.append((s ^ wrong).bit_count())
                    if label:
                        tail.append((s & y).bit_count())
            require(cap <= max(reach, default=0), (code, a, y))
            by_degree = [0]*(n+1)
            live = 0
            for t in subsets(y):
                by_degree[t.bit_count()] += coeff[t]
                if coeff[t]:
                    live = max(live, t.bit_count())
            require(live <= max(tail, default=0))
            require(sum(by_degree) == values[y])
            for d in range(1, n+1):
                worst[d] += cap >= d
                err = sum(by_degree[d:])
                high += live >= d
                require(not err or live >= d)
                if [i for i in tail if i >= d] == [d]:
                    isolated += 1
                    require(abs(err) == 1, (code, a, y, d))
                for row, char in zip(errors, (0, 2, 3, 5)):
                    row[d] += int(bool(err % char if char else err))
    for d in range(1, n+1):
        total = sum(law(s.bit_count(), d) for s, _, _ in paths)
        require(worst[d] <= samples*total)
        require(total <= len(paths)*Fraction(2, 3)**d)
        require(all(row[d] <= samples*total for row in errors))
        require(num_sparse[d] <= len(paths)*(1 << (d-1))*len(cube))
    return [sum(worst), *(sum(z) for z in errors), isolated, high]


def and_example():
    n, j, h = 26, 5, 20
    full = (1 << n)-1
    successful = 0
    for z in combinations(range(n), j):
        a = full ^ sum(1 << i for i in z)
        # Choose all five positions before looking at any answer.
        chosen = [i for i in range(n) if not (a >> i) & 1]
        mask = sum(1 << i for i in chosen)
        require(len(chosen) == j and (a ^ mask) == full)
        # The completed point is a one and every remaining bit is sensitive.
        require((full ^ mask).bit_count() == h+1)
        require(all(a ^ mask ^ (1 << i) != full for i in range(n) if (a >> i) & 1))
        successful += 1
    lhs = Fraction(successful, 2**(n+j))
    bound = Fraction(n+1, 2**h)
    require(successful == 65780 and lhs > bound)
    candidates = [(l, l-q-1, q) for l in range(1, n+1) for q in range(l)
                  if comb(l, q) > (l+1)*2**(2*q+1)]
    require(min(candidates)[0] == 26)
    return dict(bits=n, leaves=n+1, steps=j, cutoff=h,
                epsilon=str(Fraction(n+1, 2**(h//2))), successful_anchors=successful,
                event_numerator=successful, claimed_numerator=int(bound*2**(n+j)),
                denominator=2**(n+j), excess=str(lhs-bound),
                violating_fixed_weight_events_at_first_length=candidates)


def main():
    result = {'and': and_example()}
    for n, codes in ((3, range(256)), (4, [(i*40503+32749) % 65536 for i in range(256)])):
        sums = list(map(sum, zip(*(check_table(c, n) for c in codes))))
        result[f'n{n}'] = dict(tables=len(codes), pairs=len(codes)*4**n,
                               probe_subsets=len(codes)*8**n,
                               cutoff_tests=n*len(codes)*4**n,
                               adaptive_union_failures=sums[0],
                               errors_over_integers_mod2_mod3_mod5=sums[1:5],
                               isolated=sums[5], high_live=sums[6])
    print(json.dumps(result, sort_keys=True, indent=2))


if __name__ == '__main__':
    main()
