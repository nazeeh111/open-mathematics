"""End-to-end classification of all monotone functions on at most five bits."""
from collections import Counter
from fractions import Fraction
import json

from learner import learn, require
from core import predict, shape
from optimum import optimum, truth
from parse_costs import costs
from recover import Unsupported
from structure import tables


def verify(n):
    count = Counter()
    for t in tables(n):
        count["tables"] += 1
        m = (1 << n)-1
        best = optimum(n, t)
        parsible = bool(costs(n, t, 3, 3, True))
        seen = set()

        def oracle(x):
            require(0 <= x <= m and x not in seen)
            seen.add(x)
            return bool((t >> x) & 1)

        try:
            out, info = learn(n, best.leaves, Fraction(1, 8), oracle, 3, 3)
        except Unsupported:
            require(not parsible)
            count["outside"] += 1
            continue
        require(parsible and info["oracle"]["membership"] == len(seen))
        require(truth(n, lambda x: predict(out, x)) == t)
        count["learned"] += 1
        count["queries"] += len(seen)
        count["inputs"] += 1 << n
        tree = shape(out)
        require(tree["leaves"] >= best.leaves)
        count["larger"] += int(tree["leaves"] > best.leaves)
        if info["compiler"]:
            p = info["compiler"]
            require(best.rank <= p["used"] <= p["fee"]*p["scale"])
            require(p["missing"] == "0")
            count["dual"] += p["log"].get("dual", 0)
            count["wide"] += p["log"].get("gates", 0)
    return dict(n=n, **count)


if __name__ == "__main__":
    print(json.dumps([verify(n) for n in range(6)], indent=2, sort_keys=True))
