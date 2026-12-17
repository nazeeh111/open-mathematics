"""Exhaustive finite checks and actual oracle calls for the influence paper."""
from functools import cache
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import sys

from learner import bits, explain, learn, local, run, shape, spectrum


def check(ok, why="finite check"):
    if not ok:
        raise ArithmeticError(why)


def save(script, report):
    out = json.dumps(report, sort_keys=True, indent=2)+"\n"
    dst = Path(script).with_suffix(".json")
    if sys.argv[1:] == ["--record"]:
        dst.write_text(out, encoding="utf-8")
    elif sys.argv[1:]:
        raise SystemExit("Run without arguments to verify, or use --record.")
    check(dst.read_text(encoding="utf-8") == out, "certificate mismatch")
    print(dst.name, sha256(out.encode()).hexdigest())


def mask(n, i):
    return sum(1 << x for x in range(1 << n) if x >> i & 1)


def exhaustive(n, cap):
    """Generate all attainable tables, independently of the learner."""
    X = 1 << n
    U = (1 << X)-1
    columns = [mask(n, i) for i in range(n)]
    sign = [0]*X
    for s in range(1, X):
        i = next(bits(s))
        sign[s] = sign[s ^ (1 << i)] ^ columns[i]

    def force(t, i, b):
        back = (t & columns[i]) >> (1 << i) if b else t & ~columns[i]
        return back | back << (1 << i)

    @cache
    def generate(rem, d):
        if d == 0 or not rem:
            return frozenset((0, U))
        tables = {0, U}
        for i in bits(rem):
            subset = generate(rem ^ (1 << i), d-1)
            tables.update((l & ~columns[i]) | (r & columns[i])
                          for l, r in product(subset, repeat=2))
        return frozenset(tables)

    @cache
    def costs(t):
        return tuple((force(t, i, 0) ^ force(t, i, 1)).bit_count() for i in range(n))

    @cache
    def guided(t, p, b, d):
        if not b:
            return t in generate(X-1, d)
        return any(all(guided(force(t, i, z), p ^ (1 << i), b-1, d-1)
                       for z in (0, 1)) for i in bits(p))

    rows = []
    for d in range(cap+1):
        parities = [(s, sign[s]) for s in range(X) if s.bit_count() == d]
        counts = [0]*(d+1)
        error_sum = loss_sum = equals = sharp = exact = maximum = near = 0
        all_tables = generate(X-1, d)
        for t in all_tables:
            eff = costs(t)
            loss = d*X-sum(eff)
            minimum = min(eff)
            for a in range(d+1):
                check((n+1-2**a)*minimum <= (d-a)*X, "initial levels")
            maximum = max(maximum, minimum)
            dist, p = min((min(y, X-y), s) for s, char in parities
                          for y in [(char ^ t).bit_count()])
            check(2*dist <= loss, "signed parity stability")
            equals += int(2*dist == loss)
            sharp += int(2*dist == loss and dist > 0)
            error_sum += dist
            loss_sum += loss
            exact += int(dist == 0)
            if 4*dist < X:
                near += 1
                check(p == sum(1 << i for i, v in enumerate(eff) if 2*v > X),
                      "recovered support")
            for b in range(1, d+1):
                if 2**b * dist < X:
                    counts[b] += 1
                    check(guided(t, p, b, d), "parity-constrained prefix")

        rows.append(dict(d=d, tables=len(all_tables), largest_min_count=maximum,
                         bound_tight=equals, nonzero_tight=sharp, equal_parities=exact,
                         within_quarter=near, forced_prefixes=counts,
                         sum_distance_numerators=error_sum, sum_deficits=loss_sum))
    if cap == n:
        check(len(all_tables) == 1 << X)
    if n == 5 and cap == 3:
        check(maximum == X//2, "extremal address tree")
    return dict(n=n, inputs=X, levels=rows)


def pin_check(n, table, x, m):
    return all(table[y] == table[x] for y in range(1 << n) if (x ^ y) & m == 0)


def examples():
    cases = []

    def test(name, n, depth, a, k, f, mode):
        table = [f(x) for x in range(1 << n)]
        seen = set()

        def query(x):
            check(0 <= x < len(table) and x not in seen)
            seen.add(x)
            return table[x]

        counts = [sum(table[x] ^ table[x ^ (1 << i)] for x in range(1 << n))
                  for i in range(n)]
        slack = 1 << (n-depth+k)
        if mode == "minimum":
            check(min(counts)+slack >= 1 << (n-a), "minimum promise")
        else:
            check(sum(counts)+slack >= depth*(1 << n), "total promise")
        tree, log = learn(n, depth, a, k, query, mode)
        check(tree is not None)
        h, l = shape(tree)
        check(h <= depth and l <= 1 << depth)
        check(all(run(tree, x) == y for x, y in enumerate(table)), "bad returned tree")
        cases.append(dict(name=name, n=n, depth=depth, a=a, k=k, promise=mode,
                          flips=counts, queries=len(seen), height=h, leaves=l, log=log))

    # The selector deliberately comes last in the learner's root ordering.
    test("unidentified_selector", 15, 8, 1, 0,
         lambda x: ((x >> (7 if x & (1 << 14) else 0)) & 127).bit_count() & 1,
         "minimum")
    test("small_graft", 10, 9, 0, 4,
         lambda x: ((x & 511).bit_count() & 1) if x & 255 else ((x >> 9) & 1),
         "total")
    test("top_search", 11, 4, 2, 1,
         lambda x: ((x >> (3+2*(2*(x & 1) + ((x >> (1+(x & 1))) & 1)))) & 3
                    ).bit_count() & 1, "minimum")
    test("pure_parity", 6, 6, 0, 0, lambda x: x.bit_count() & 1, "total")
    check(any(v.get("guided", 0) and v.get("rejected_cut", 0)
              for e in cases for v in e["log"].values()), "did not test cut rejection")
    return cases


def anchors():
    # One quarter of the anchors reach a shortcut. The other three quarters
    # use all parity bits. Every returned nonempty certificate is tested.
    n, depth, k = 10, 10, 3
    f = lambda x: 0 if x & 3 == 0 else x.bit_count() & 1
    table = [f(x) for x in range(1 << n)]
    costs = [sum(table[x] ^ table[x ^ (1 << i)] for i in range(n)) for x in range(1 << n)]
    check(sum(costs) >= (depth-k) * len(table))
    terms = spectrum(n, depth, f)
    success = 0
    for x in range(1 << n):
        m = local(terms, n, depth, k, x)
        if x < 4:
            check(m == explain(n, depth, k, x, f))
        if m is not None:
            check(m.bit_count() <= depth and pin_check(n, table, x, m))
            success += 1
    check(2*len(table) <= 3*success and success < len(table))
    return dict(d=depth, k=k, inputs=len(table), success=success,
                deficit=depth*len(table)-sum(costs))


if __name__ == "__main__":
    report = dict(cubes=[exhaustive(4, 4), exhaustive(5, 3)],
                  learners=examples(), local=anchors())
    print([c["levels"][-1]["tables"] for c in report["cubes"]], report["local"])
    save(__file__, report)
