"""Regression tests at the interpreter's normal recursion limit."""
from fractions import Fraction as F
import json
from learner import proper, predict
from gates import require


def chain(n):
    return lambda x: (x ^ (((1 << n)-1)//3)).bit_length() % 2 == 0


def exercise(n, eps, f, leaves, depth):
    tree, stats, queries = proper(n, n+1, eps, f)
    require(stats.leaves == leaves and stats.depth == depth)
    require(stats.cut_mass == (F(1, 1 << depth) if depth < n else 0) <= eps)
    # Independently check the error bound over the whole cube. All
    # monotone endpoints agree on each finished leaf.
    lo = 0
    hi = (1 << n)-1
    todo = [(tree, lo, hi, 0)]
    uncertain = F(0)
    seen = 0
    while todo:
        t, x, y, d = todo.pop()
        if type(t) is bool:
            seen += 1
            require(predict(tree, x) == predict(tree, y) == t)
            if f(x) != f(y):
                uncertain += F(1, 1 << d)
            else:
                require(t == f(x))
        else:
            i, l, r = t
            b = 1 << i
            require((y ^ x) & b)
            todo.extend(((l, x, y ^ b, d+1), (r, x | b, y, d+1)))
    require(seen == leaves and uncertain == stats.cut_mass)
    return dict(n=n, epsilon=str(eps), leaves=seen, max_depth=depth,
                uncertain_exponent=(-depth if uncertain else None), queries=queries)


if __name__ == "__main__":
    a = exercise(512, F(1, 8), chain(512), 313, 312)
    b = exercise(1024, F(1, 1 << 240), bool, 1025, 1024)
    print(json.dumps([a, b], indent=2, sort_keys=True))
