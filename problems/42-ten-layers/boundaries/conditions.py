"""Transfer a failed completion to other prefixes using point values and bit tests.

A record ["vary", i, ...] uses one bit at wire i per listed raw input.
A record ["equal", k, x, a, y, b] rules out both pairings at boundary k.
All wire indices are one-based.
"""
import argparse
from collections import defaultdict
from itertools import combinations, pairwise
import json
from pathlib import Path

from learn import binary_oracle
from tails import chain, check, ports, read, run


def extract(learner):
    """The queries have terminated negatively. Save a condition independent of the prefix."""
    levels, raw, n = learner.levels, learner.raw, learner.n
    check(learner.reason in ("path", "four consecutive levels"), "expected a refutation")

    def varies(i, selected):
        data = ["vary", i+1]
        for k in (selected[0], selected[-1]):
            s = levels[k].incident[i]
            a, b = raw[s][1:3]
            data.append(a if (learner.value(a) ^ chain(n, k)) & (1 << i) else b)
        return data

    def unit(t, u):
        k = n-1-t[0].bit_count()
        words = raw[t][1:3]+raw[u][1:3]
        for x in words:
            for i in ports(learner.value(x) ^ chain(n, k)):
                if not k-2 <= i <= k+1:
                    return ["vary", i+1, x]

        data = ["equal", k]
        for mode in (0, 1):
            def bad():
                for x in words:
                    w = learner.value(x)
                    for a in (0, 1):
                        i, j = k-1-a, k+(a ^ mode)
                        if digit(n, w, i) == digit(n, w, j):
                            return x, a
                raise ValueError("missing pairing conflict")
            data.extend(bad())
        return data

    if learner.reason == "four consecutive levels":
        for k in range(1, n-3):
            common = (levels[k].value & levels[k+1].value &
                      levels[k+2].value & levels[k+3].value)
            if common:
                return [varies(next(ports(common)), range(k, k+4))]
        raise ValueError("missing long interval")

    required, links = {}, {}
    for k in range(1, n):
        if levels[k].conflict:
            required[k] = unit(*levels[k].conflict)
    for k in range(1, n-1):
        both = levels[k].value & levels[k+1].value
        if not both:
            continue
        links[k] = varies(next(ports(both)), [k, k+1])
        if k+2 < n and (three := both & levels[k+2].value):
            end = varies(next(ports(three)), [k, k+1, k+2])
            required.setdefault(k, end)
            required.setdefault(k+2, end)
    for p, q in pairwise(sorted(required)):
        if (q-p) % 2 and all(j in links for j in range(p+1, q-1, 2)):
            return [required[p], required[q]] + [links[j] for j in range(p+1, q-1, 2)]
    raise ValueError("no inconsistent interval")


def digit(n, w, i):
    return 0 if i < 0 else 1 if i >= n else (w >> i) & 1


def laws(n, records):
    """A test (x,i,j) asks for equality of bits i,j on the same input x.
    Index -1 means a constant zero, and n means a constant one.
    """
    check(type(n) is int and n >= 2, "width")
    check(type(records) is list and 1 <= len(records) <= n+1, "record count")
    tests, clauses = [], []

    def width(w):
        check(type(w) is int and 0 <= w < 1 << n, "raw input")
        k = n-w.bit_count()
        check(0 < k < n, "trivial level")
        return k

    for row in records:
        check(type(row) is list and 3 <= len(row) <= 6, "record length")
        if row[0] == "vary":
            check(len(row) <= 4 and type(row[1]) is int and 1 <= row[1] <= n, "wire")
            i = row[1]-1
            levels = set()
            for x in row[2:]:
                k = width(x)
                tests.append((x, i, n if i < k else -1))
                levels.update(range(i+1, k+1) if i < k else range(k, i+1))
            # Any four consecutive levels using a wire already suffice.
            clauses.extend(combinations(sorted(levels)[:4], 2))
        else:
            check(row[0] == "equal" and len(row) == 6, "record type")
            k = row[1]
            for mode, (x, a) in enumerate((row[2:4], row[4:6])):
                check(type(k) is int and k == width(x), "level")
                check(type(a) is int and a in (0, 1), "offset")
                tests.append((x, k-1-a, k+(a ^ mode)))
            clauses.append((k, k))
    check(len(tests) <= n+1, "too many tests")
    return tests, clauses


def holds(n, tests, point):
    for x, i, j in tests:
        w = point(x)
        if digit(n, w, i) != digit(n, w, j):
            return False
    return True


def impossible(n, clauses):
    """Opposite implication paths on the final boundary choices."""
    successors = defaultdict(list)
    for k in range(1, n-1):
        successors[k].append(-k-1)
        successors[k+1].append(-k)
    for k, l in clauses:
        successors[-k].append(l)
        successors[-l].append(k)

    def reach(k):
        seen, todo = set(), [k]
        while todo:
            u = todo.pop()
            if u == -k:
                return True
            if u not in seen:
                seen.add(u)
                todo.extend(successors[u])
        return False

    return any(reach(k) and reach(-k) for k in range(1, n))


def check_rule(n, point, records):
    tests, clauses = laws(n, records)
    check(impossible(n, clauses), "boundary conditions remain consistent")
    check(holds(n, tests, point), "prefix outside the refuted set")
    return len(tests)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("width", type=int)
    cli.add_argument("prefix", type=Path)
    cli.add_argument("--check", type=Path, help="check a supplied condition on this prefix")
    args = cli.parse_args()
    rows = read(args.prefix, args.width)
    if args.check:
        def point(w):
            for row in rows:
                w = run(w, row)
            return w
        count = check_rule(args.width, point, json.loads(args.check.read_text()))
        print("Verified conditional exclusion using", count, "tests")
    else:
        service = binary_oracle(args.width, rows)
        answer = service.solve()
        check("squares" in answer, "the prefix has a completion")
        witness = extract(service)
        check_rule(args.width, service.point, witness)
        print(json.dumps(witness, indent=2))
