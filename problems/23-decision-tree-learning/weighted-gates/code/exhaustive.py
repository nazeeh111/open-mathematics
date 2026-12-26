"""Check all capped transversals, genuine label queries, and hidden narrow gates."""
from collections import Counter
from fractions import Fraction
import json

from recover import Unsupported, covers, identify
from prices import compile_tree, width
from preferred import compile_tree as favorite
from core import bits, predict, require, run, shape, subs, support
from optimum import optimum, truth
from structure import tables, extremal


def verify_covers(domain, family):
    count = Counter()
    for b in (True, False):
        e = {c for y, c in family if y == b}
        dual = {c for y, c in family if y != b}
        require(all(all(a & t for a in e) and
                    all(any(a & t == i for a in e) for i in bits(t)) for t in dual))
        for cut in sorted({1, 2, 3, max(1, len(dual)-1), len(dual)+1}):
            answers = run(covers(domain, e, cut))
            require(len(answers) == len(set(answers)) == min(cut, len(dual)))
            require(set(answers) <= dual)
            count["caps"] += 1
            count["early"] += int(len(dual) > cut)
            count["reported"] += len(answers)
    return count


def exercise(n, t, k, terms, o, count):
    seen = set()

    def query(x):
        require(0 <= x < 1 << n and x not in seen)
        seen.add(x)
        return bool((t >> x) & 1)

    bound = min(width(terms, False), width(terms, True))
    try:
        g, r = identify(n, o.leaves, query, 2, k)
    except Unsupported:
        require(bound > k)
        count["rejections"] += 1
        return
    require(len(seen) == r.events["membership"])
    require(set(g.terms) == terms and truth(n, g.evaluate) == t)
    tree, report = compile_tree(g, o.leaves, Fraction(1, 4), 2, k)
    require(truth(n, lambda x: predict(tree, x)) == t)
    require(shape(tree)["leaves"] >= o.leaves)
    require(report.get("used", 0) >= o.rank)
    second, info = favorite(g, o.leaves, Fraction(1, 4), 2, k)
    require(truth(n, lambda x: predict(second, x)) == t)
    require(info.get("used", 0) >= o.rank)
    require(info.get("height", 0) <= report.get("height", 0))
    for key in ("cubes", "noncubes", "prefix_nodes", "conjunctions", "without"):
        count[key] += info.get("log", {}).get(key, 0)
    a, b = shape(tree)["leaves"], shape(second)["leaves"]
    count["fewer"] += int(b < a)
    count["more"] += int(b > a)
    for v in g.walk():
        if v.key == 0 and support(v.terms).bit_count() > 2:
            require(2 <= min(width(v.terms, b) for b in (True, False)) <= k)
    count["successes"] += 1
    count["points"] += 1 << n
    count["calls_to_oracle"] += len(seen)
    count["proper_width_extension"] += int(bound > k)
    count["max_height"] = max(count["max_height"], report.get("height", 0))
    for key in ("dnf", "cnf", "dual_cap", "failed_width", "missing_pin",
                "too_long", "false_split", "false_selector"):
        count[key] += r.events[key]
    for key in ("priced_gates", "dual_gates", "priced_children", "free_inputs"):
        count[key] += report.get("log", {}).get(key, 0)


def small(n):
    a = Counter()
    checks = {2: Counter(), 3: Counter()}
    for t in tables(n):
        f = lambda x: bool((t >> x) & 1)
        domain = (1 << n)-1
        terms = extremal(domain, f)
        o = optimum(n, t)
        a.update(verify_covers(domain, terms))
        a["tables"] += 1
        if o.v:
            for b in (False, True):
                leaves = sum(1 for y, _ in terms if y != b)
                upper = width(terms, b)*o.v
                require(leaves <= upper)
                a["sides"] += 1
                a["tight"] += int(leaves == upper)
        for k in checks:
            exercise(n, t, k, terms, o, checks[k])
    require(a["tables"] == (2, 3, 6, 20, 168, 7581)[n])
    return dict(n=n, dual=a, costs=checks)


if __name__ == "__main__":
    print(json.dumps([small(n) for n in range(6)], indent=2, sort_keys=True))
