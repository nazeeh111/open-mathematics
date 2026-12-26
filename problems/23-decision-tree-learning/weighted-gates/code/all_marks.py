"""Check all hidden targets on at most five bits and independently optimize marks."""
from collections import Counter
from fractions import Fraction
import json

from marked import compile_tree, compatible
from recover import Unsupported, identify
from core import bits, predict, require, subs
from parse_costs import costs, marks
from optimum import optimum, truth
from structure import extremal, tables


def verify(n):
    m = (1 << n)-1
    events = Counter()
    by_k = {k: Counter() for k in (2, 3)}
    for f in tables(n):
        events["tables"] += 1
        p = lambda x: bool((f >> x) & 1)
        terms = extremal(m, p)
        computed = {a for a in subs(m) if a and compatible(terms, a)}
        require(computed == set(marks(f, m)))
        events["subsets"] += m
        events["accepted_marks"] += len(computed)
        o = optimum(n, f)
        for k, entry in by_k.items():
            profiles = costs(n, f, 2, k, True)
            try:
                g, receipt = identify(n, o.leaves, p, 2, k)
            except Unsupported:
                require(not profiles)
                entry["outside"] += 1
                continue
            require(profiles)
            h = min(map(max, profiles)) if n else 0
            tree, log = compile_tree(g, o.leaves, Fraction(1, 16), 2, k)
            r = log.get("height", 0)
            require(h <= r <= (k-1)*h)
            require(truth(n, lambda x: predict(tree, x)) == f)
            entry["verified"] += 1
            entry["points"] += 1 << n
            entry["slots"] += log.get("log", {}).get("multiple", 0)
            entry["optimal"] += int(r == h)
            entry["queries"] += receipt.events["membership"]
    return dict(n=n, counts=events, tests=by_k)


if __name__ == "__main__":
    print(json.dumps([verify(n) for n in range(6)], sort_keys=True, indent=2))
