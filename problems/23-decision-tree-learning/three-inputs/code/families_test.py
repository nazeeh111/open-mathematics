"""Membership-only instances. Every emitted leaf is checked at both corners."""
from fractions import Fraction
from math import comb
import json
from learner import compile_tree, height, identify, require
from core import predict
from families import check_tree
from marked import height as one_live


def layer(m, a, data):
    """At a selected centers stop. Below a, use their private subtrees."""
    size, bound, sub = data
    def evaluate(x):
        active = x & ((1 << m)-1)
        if active.bit_count() >= a:
            return True
        for j in range(m):
            if active >> j & 1 and sub((x >> (m+size*j)) & ((1 << size)-1)):
                return True
        return False
    upper = comb(m, a)+sum(comb(m, j)*bound**j for j in range(a))
    return m+m*size, upper, evaluate


def copies(m, a, h):
    p = (1, 2, bool)
    for _ in range(h):
        p = layer(m, a, p)
    return p


def check(data, k, dual=False):
    n, s, f = data
    mask = (1 << n)-1
    eps = Fraction(1, 64)
    seen = set()

    def target(x):
        return not f(x ^ mask) if dual else f(x)

    def oracle(x):
        require(0 <= x <= mask and x not in seen)
        seen.add(x)
        return target(x)

    g, ask = identify(n, s, oracle, 3, k)
    require(ask.events["membership"] == len(seen))
    t, info = compile_tree(g, s, eps, 3, k)
    proof = check_tree(t, target, n, eps)
    require(proof["uncertain"] == 0)
    if n <= 16:
        require(all(predict(t, x) == g.evaluate(x) == target(x) for x in range(1 << n)))
    return dict(n=n, s=s, k=k, dual=dual, calls=len(seen), terms=len(g.terms),
                old=one_live(g, 3), new=height(g, 3), tree=proof, compiler=info)


if __name__ == "__main__":
    majority = (3, 6, lambda x: x.bit_count() >= 2)
    triple = layer(4, 4, majority)
    cases = [check(triple, 4, b) for b in (False, True)]
    require(all(a["compiler"]["log"]["most_marked"] == 4 for a in cases))
    require(any(a["compiler"]["log"]["final_3"] > 0 for a in cases))
    for b in (False, True):
        result = check(copies(3, 3, 2), 3, b)
        require(result["new"] == 1 and result["old"] == 2)
        cases.append(result)
    print(json.dumps(cases, sort_keys=True, indent=2))
