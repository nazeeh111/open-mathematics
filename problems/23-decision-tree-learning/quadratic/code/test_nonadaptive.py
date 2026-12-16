"""Checks of deterministic membership plans and exact compilation.

All outputs are reproduced from hidden callbacks. The small exhaustive
part computes the minimum unambiguous width independently by exact cover.
"""
from fractions import Fraction
from functools import cache
from itertools import product
import json
from math import comb
from pathlib import Path
import sys

from learner import run, size_depth
from nonadaptive import (binary, colors, compile_tree, field_dimension, learn,
                         projections, recover, spectrum, support)


def check(test, msg):
    if not test:
        raise ArithmeticError(msg)


def exact_width(n):
    cubes = []
    for labels in product([-1, 0, 1], repeat=n):
        accept = sum(1 << x for x in range(1 << n) if all(
            b < 0 or x >> i & 1 == b for i, b in enumerate(labels)))
        cubes.append((accept, n-labels.count(-1)))

    @cache
    def optimum(mask):
        if not mask:
            return 0
        return min(max(c, optimum(mask ^ t)) for t, c in cubes
                   if t & (mask & -mask) and t & mask == t)
    return optimum


def small():
    inputs = functions = 0
    by_width = [0]*4
    max_height = [0]*4
    for n in range(4):
        width = exact_width(n)
        plans = {}
        for mask in range(1 << (1 << n)):
            w = width(mask)
            seen = []

            def ask(x):
                check(0 <= x < 1 << n, "invalid input")
                seen.append(x)
                return mask >> x & 1

            tree = learn(n, w, ask)
            check(plans.setdefault(w, tuple(seen)) == tuple(seen), "answer-dependent plan")
            count, depth = size_depth(tree)
            check(depth <= w*(w+1)//2 and count <= 1 << depth, "width-to-depth")
            by_width[w] += 1
            max_height[w] = max(max_height[w], depth)
            for x in range(1 << n):
                check(run(tree, x) == mask >> x & 1, "inexact tree")
                inputs += 1
            functions += 1
    return dict(functions=functions, inputs=inputs, by_width=by_width, max_height=max_height)


def direct(n, value):
    return tuple((m, r) for m in range(1 << n) if (r := Fraction(
        sum((-1)**(value(x)+(x & m).bit_count()) for x in range(1 << n)), 1 << n)))


def fourier():
    # Field compression and the full-cube shortcut are tested separately.
    n, k = 7, 4
    targets = [lambda x: int((x & 3) == 3),
               lambda x: (x >> 1 if x & 1 else x >> 6) & 1,
               lambda x: ((x >> 3) ^ (x >> 4) ^ (x >> 1)) & 1]
    total = recovered = 0
    collisions = []
    d = field_dimension(n, k)
    for f in targets:
        wanted = direct(n, f)
        masks = [s for s, _ in wanted]
        check(len(masks) <= k, "sparse example")
        y = recover(n, k, lambda x: 1-2*f(x))
        check(y == wanted, "Walsh reconstruction")
        bad = 0
        for points in projections(n, k):
            names = {tuple((s & points[1 << j]).bit_count() & 1
                           for j in range(d)) for s in masks}
            bad += int(len(names) < len(masks))
            total += 1
        check(2*bad < 1 << d and bad <= (n-1)*comb(len(masks), 2), "hash isolation")
        tree = compile_tree(binary(y))
        check(all(run(tree, x) == f(x) for x in range(1 << n)), "lifted tree")
        recovered += 1
        collisions.append(bad)
    check(max(collisions) > 0, "collision test not exercised")
    return dict(targets=recovered, hashes=total, collisions=collisions,
                field_size=1 << d)


def hidden():
    # Short coordinates only in the generator. The learner knows the
    # upper bounds, never the two locations or the constant.
    n = 73
    m, maps = colors(n, 2)
    check(m == 64 and len(maps) == 448, "color parameters")
    pair_counts = [[0]*i for i in range(n)]
    for h in maps:
        for i in range(n):
            for j in range(i):
                pair_counts[i][j] += int(h[i] == h[j])
    most = max(max(t, default=0) for t in pair_counts)
    check(most <= 4*n.bit_length() and most, "colors never collide or collide too often")
    a, b = next((i, j) for i in range(n) for j in range(i) if pair_counts[i][j] == most)
    targets = [(a, b, 0), (a, b, 1), (0, n-1, 0)]
    plans = []
    for i, j, offset in targets:
        def value(x):
            return offset ^ ((x >> i) & 1) ^ ((x >> j) & 1)
        asked = []
        terms = spectrum(n, 2, lambda x: asked.append(x) or value(x), sparse=1, relevant=2)
        check(terms == (((1 << i) | (1 << j), Fraction((-1)**offset)),), "variable recovery")
        tree = compile_tree(binary(terms))
        check(support(terms).bit_count() == 2, "active coordinates")
        for bits in range(4):
            x = ((bits & 1) << i) | ((bits >> 1) << j)
            check(run(tree, x) == value(x), "signed parity")
        plans.append(asked)
    check(plans[0] == plans[1] == plans[2], "nonadaptive")
    check(len(set(plans[0])) == len(plans[0]), "repeated query")
    return dict(n=n, colors=m, projections=len(maps), max_collisions=most,
                queries=len(plans[0]), targets=targets)


def addressing():
    n, w = 9, 2
    targets = set()
    for i in range(1, n):
        for j in range(1, n):
            bits = sum(((x >> (i if x & 1 else j)) & 1) << x for x in range(1 << n))
            check(bits.bit_count() == 1 << (n-1), "bias")
            targets.add(bits)
    check(len(targets) == (n-w+1)**(1 << (w-1)), "count")
    gap = min((x ^ y).bit_count() for x in targets for y in targets if x != y)
    check(gap == 1 << (n-w) and n*gap > 2*(1 << n), "distance")
    return dict(n=n, width=w, functions=len(targets), minimum_hamming=gap)


if __name__ == "__main__":
    result = dict(small=small(), walsh=fourier(), hidden=hidden(), addresses=addressing())
    name = Path(__file__).with_name("nonadaptive.json")
    data = json.dumps(result, sort_keys=True, indent=2)+"\n"
    if sys.argv[1:] == ["--write"]:
        name.write_text(data)
    check(data == name.read_text(), "stale certificate")
    print(result)
