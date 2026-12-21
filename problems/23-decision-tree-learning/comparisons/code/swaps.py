"""Check the grouping procedure by explicit permutations and unrestricted fitting."""
from collections import Counter
from itertools import permutations, product
from math import factorial
from random import Random
import json

from compare import check, predict
from grouped import classes, grouped, learn
from observations import shape, validate
from pivotal import fit, subsets


def symmetrize(n, hist, groups):
    """Push every actual observation through every block permutation."""
    new = Counter()
    for images in product(*(permutations(g) for g in groups)):
        mapping = dict(pair for g, p in zip(groups, images) for pair in zip(g, p))
        for (x, b), count in hist.items():
            z = sum(((x >> i) & 1) << mapping[i] for i in range(n))
            new[z, b] += count
    return new


def compare():
    n = 3
    full = {(m, b) for m in range(1 << n) for b in subsets(m)}
    comparisons = 0
    checks = 0
    options = [((0, 1, 2),), ((0, 2), (1,)), ((0,), (1,), (2,))]
    for truth in range(256):
        def f(x):
            return bool((truth >> x) & 1)

        groups, _ = classes(n, range(1 << n), f)
        for i in range(n):
            for j in range(i):
                same = any(i in g and j in g for g in groups)
                m = (1 << i) | (1 << j)
                true_swap = all(f(x) == f(x ^ m) for x in range(1 << n)
                                if (x & m).bit_count() == 1)
                check(true_swap == same)
                checks += 1
        g = options[truth % len(options)]
        hist = Counter({(x, f(x)): x+1 for x in range(1 << n)})
        sym = symmetrize(n, hist, g)
        for s in (1, 2, 3, 5, 8):
            loss, _ = fit(n, s, full, sym)
            t, info = grouped(g, s, hist)
            actual = sum(c for (x, y), c in sym.items() if predict(t, x) != y)
            count = shape(t)[0].total()
            check(count == info["leaves"] and count <= s)
            check(loss == info["loss"] == actual)
            check(info["normalizer"] == sym.total())
            comparisons += 1
    return dict(n=n, functions=256, fitted=comparisons, pairs=checks)


def tribes(r, exhaustive):
    """Interlace the groups so adjacent indices alone do not identify them."""
    n = r*r
    masks = [sum(1 << (i+j*r) for j in range(r)) for i in range(r)]

    def f(x):
        return any((x & mask) == mask for mask in masks)

    s = (r+1)**r
    rng = Random(20261221)
    if exhaustive:
        words = range(1 << n)
        hist = Counter((x, f(x)) for x in range(1 << n))
    else:
        words = [rng.getrandbits(n) for _ in range(4500)]
        hist = Counter((x, f(x)) for x in (rng.getrandbits(n) for _ in range(15000)))
    t, info = learn(n, s, words, f, hist)
    check(info["normalizer"] == hist.total()*factorial(r)**r)
    check(info["groups"] == [r]*r)
    check(info["states"] == ((r+2)*(r+1)//2)**r)
    check(info["loss"] == 0)
    ys = [f(x) for x in range(1 << n)]
    size, err = validate(ys, t, s)
    check(size == info["leaves"] and err == 0)
    return dict(n=n, s=s, r=r, exhaustive=exhaustive, train=len(words), fresh=hist.total(),
                verified=len(ys), error_count=err, **info)


if __name__ == "__main__":
    print(json.dumps(dict(comparisons=compare(), examples=[tribes(3, False), tribes(4, True)]),
                     indent=2, sort_keys=True))
