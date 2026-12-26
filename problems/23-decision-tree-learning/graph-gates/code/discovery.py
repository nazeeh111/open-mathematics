"""An optional entry point when the small-gate arity bound is unknown."""
from learner import compile_tree, identify, require
from recover import Unsupported


def learn(n, s, eps, oracle):
    require(n >= 0 and s >= 1 and 0 < eps < 1)
    seen = {}
    attempts = []

    def label(x):
        if x not in seen:
            seen[x] = bool(oracle(x))
        return seen[x]

    d = 2
    while True:
        attempts.append(d)
        try:
            g, _ = identify(n, s, label, d, 2)
            break
        except Unsupported:
            require(d < n)
            d = min(n, 2*d)
    tree, receipt = compile_tree(g, s, eps, d)
    return tree, dict(arities=attempts, membership=len(seen), compiler=receipt)
