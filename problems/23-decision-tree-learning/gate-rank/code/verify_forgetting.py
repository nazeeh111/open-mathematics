"""Nontrivial replacements, caps and address tests for the residual search."""
from itertools import combinations
from json import dumps
from math import comb, isqrt
from random import Random

from adaptive import fourier_budgets
from interaction import adjacency
from shadow import coefficients, fit, recover, restrict
from trees import bits, demand, leaves, summary
from verify_shadow import crossing


def contexts():
    controls = [1 << j for j in range(5)]
    for j in range(5):
        fixed = (1 << j)-1
        for o in range(1 << j):
            yield fixed, o, fixed, o, controls[j]
    for j in range(5):
        point = controls[(j-1) % 5] | controls[(j+1) % 5]
        for b in range(2):
            yield 31, point | b << j, 31 ^ controls[j], point, controls[j] << 5


def check_cycle():
    demand(recover(10, crossing, limit=111) is None, 'cap not enforced')
    p, masks = recover(10, crossing, limit=112)
    count = erasures = 0
    for actual, path, keep, saved, nxt in contexts():
        demand(keep | nxt in masks, 'no next support')
        demand(restrict(p, actual, path) == restrict(p, keep, saved), 'different polynomials')
        for z in range(1024):
            demand(crossing((z & ~actual) | path) == crossing((z & ~keep) | saved),
                   'different residuals')
        count += 1
        erasures += int(keep != actual)
    demand((count, erasures) == (41, 10), 'missing occurrence')
    print(dumps(dict(case='histories', occurrences=count, discarded=erasures,
                     words_per_test=1024, masks=len(masks)), sort_keys=True))
    return masks


def check_nested(masks):
    # Validate the representative substitution in Proposition 5.1 on
    # a fixed set of fresh original-cube words. No 100-bit truth table.
    rng = Random(64071)
    cases = 0
    observed = {}
    def certificate(b):
        if b not in observed:
            x = 1023 if b else 0
            for i in bits(1023):
                if crossing(x ^ i) == b:
                    x ^= i
            m = x if b else x ^ 1023
            demand(m in masks and crossing(x) == b, 'certificate support')
            observed[b] = (m, m if b else 0)
        return observed[b]
    def actual(x):
        return crossing(sum(crossing(x >> (10*j) & 1023) << j for j in range(10)))
    for read, pins, use, vals, next_block in contexts():
        block = next_block.bit_length()-1
        patches = 0
        patch_values = 0
        for u in bits(use):
            m, o = certificate(int(bool(u & vals)))
            shift = 10*(u.bit_length()-1)
            patches |= m << shift
            patch_values |= o << shift
        for seen, ones, kept, values, target in contexts():
            m = patches | kept << (10*block)
            o = patch_values | values << (10*block)
            demand(use | next_block in masks and kept | target in masks, 'support factors')
            for _ in range(8):
                z = rng.getrandbits(100)
                query = z >> (10*block) & 1023
                answer = crossing((query & ~seen) | ones)
                expected = crossing((sum(crossing(z >> (j*10) & 1023) << j
                                    for j in range(10)) & ~(read | next_block))
                                    | pins | (answer << block))
                demand(actual((z & ~m) | o) == expected, 'nested mismatch')
                cases += 1
    print(dumps(dict(case='nested', n=100, prefixes=41*41, comparisons=cases,
                     seed=64071, words_per_test=8), sort_keys=True))


def address(d, n, solve):
    pairs = list(combinations(range(n), 2))
    words = [x for x in range(1 << d) if x.bit_count()*2 == d]
    demand(len(pairs) <= len(words) == comb(d, d//2), 'allocation')
    data = {x: (1 << (i+d)) | (1 << (j+d)) for x, (i, j) in zip(words, pairs)}
    mask = (1 << d)-1
    def oracle(x):
        a = x & mask
        if a in data:
            return int(x & data[a] == data[a])
        return int(a.bit_count()*2 > d)
    dim = d+n
    demand(all(oracle(x) <= oracle(x | i) for x in range(1 << dim)
               for i in bits(((1 << dim)-1) ^ x)), 'nonmonotone')
    true = coefficients(range(1 << dim), oracle)
    demand(all(dict(true).get(mask | p) == (-1)**(d//2) for p in data.values()),
           'full coefficient missing')
    g = adjacency(dim, true)
    demand(all(g[1 << i] | 1 << i == (1 << dim)-1 for i in range(dim)), 'graph')
    out = dict(case='pairs', controls=d, data=n, pairs=len(data), terms=len(true),
               edges=dim*(1 << (dim-1)))
    if solve:
        p, family = recover(dim, oracle, stats=out)
        demand(p == true, 'recovered polynomial')
        tree = fit(p, family, size=1 << (d+2))
        demand(tree is not None, 'no one-mask fit')
        for u, o, b in leaves(tree):
            demand(oracle(o) == oracle(o | (((1 << dim)-1) ^ u)) == b,
                   'incorrect leaf')
        out['result'] = summary(tree)
    print(dumps(out, sort_keys=True), flush=True)


if __name__ == '__main__':
    for v in range(12):
        for n in range(65):
            got = set(fourier_budgets(n, v))
            demand(got == {(k, j) for k in range(1, n+1) for j in range(n+1)
                           if k*(1+v+j) == n}, 'missing trial')
    check_nested(check_cycle())
    address(6, isqrt(comb(6, 3)), True)
    address(6, 6, False)
