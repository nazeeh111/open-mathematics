"""Check the new joint tables by direct distances and a three-state rule.

The contact histograms classify letters against the original even/odd seed.
The three states are certificates of specific cross comparisons. No
assumption is made that a failed comparison precludes all separation.
"""
from collections import Counter
from functools import cache
from itertools import combinations, product
from pathlib import Path
import gzip
import json

if not __debug__:
    raise RuntimeError("enable assertions")

root = Path(__file__).resolve().parents[1]
source = root / "marks" / "ingredients.json"
doc = json.loads(source.read_bytes() if source.exists()
                 else gzip.decompress(source.with_suffix(".json.gz").read_bytes()))
aux = doc["auxiliary"]
keys = "ABDFHNVWXYZ"
core = set("AD AF AH AN AW AX AZ BH BV DF DN DV DW DY DZ HN HY HZ NV VW VX".split())
edges = {0: core, 1: core | {"FH", "HW"}, -1: core | {"FV", "VZ"}}
assert set(keys) == set(aux["atoms"]) and len(core) == 21


def read(name):
    return json.loads((root / "matching" / (name + "-plan.json")).read_bytes())


def pair(x, y):
    return min(x, y) + max(x, y)


def lift(l, r):
    return l if r == -l else 0


def closure():
    for l, r in product(edges, repeat=2):
        def apart(x, y):
            return pair(x[0], y[0]) in edges[l] or pair(x[1], y[1]) in edges[r]
        rule = aux["binary"]
        for labels in rule.values():
            assert all(apart(x, y) for x, y in combinations(labels, 2))
        actual = {a+b for a, b in combinations(keys, 2)
                  if all(apart(x, y) for x in rule[a] for y in rule[b])}
        assert actual == edges[lift(l, r)]
    flip = aux["flip"]
    assert {pair(flip[x], flip[y]) for x, y in edges[1]} == edges[-1]


def digits(i):
    return tuple(i//7**j % 7 for j in range(5))


def image(i):
    a, b, c, d, e = digits(i)
    return sum((x % 7)*7**j for j, x in enumerate((a, 2-c, e, b, 2-d)))


@cache
def closed(i):
    return frozenset(sum((x % 7)*7**j for j, x in enumerate(u))
                     for u in product(*(range(t-1, t+2) for t in digits(i))))


def cover(words):
    return set().union(*(closed(i) for i in words))


def points(table):
    f = doc["factors"]
    even, odd = cover(f[1]), cover(f[2] + f[3])
    out, contacts = {}, {}
    for c in keys:
        w = table[c]
        assert len(w) == len(set(w)) > 0 and all(type(i) is int and 0 <= i < 7**5 for i in w)
        assert all(v not in closed(u) for u, v in combinations(w, 2))
        out[c] = cover(w)
        cnt = Counter((image(i) in even, image(i) in odd) for i in w)
        assert not cnt[False, False]
        contacts[c] = cnt[True, False], cnt[False, True], cnt[True, True]
    assert {x+y for x, y in combinations(keys, 2) if out[x].isdisjoint(table[y])} == edges[1]
    return contacts


def rule(expr):
    it = iter(expr)

    def walk():
        token = next(it)
        if token in "ab":
            return 1 if token == "a" else -1
        assert token == "("
        value = lift(walk(), walk())
        assert next(it) == ")"
        return value

    value = walk()
    assert next(it, None) is None
    return value


def books():
    common = set(aux["rowsets"]["4"])
    common.remove("NVAB")
    common.remove("VVNV")
    common.update(["ZVAB", "HVFV"])
    a = common - {"HADH", "VADB"} | {"VAD*"}
    b = common - {"NVNA", "ZVVV"} | {"NVFA", "NVHV"}
    assert len(a) == 28 and len(b) == 29
    tests = 0
    for rows, expected in [(a, {("DVHA", "HVFV")}),
                           (b, {("DVHA", "HVFV"), ("NVFA", "NVHV")})]:
        missing = set()
        for r, s in combinations(sorted(rows), 2):
            tests += 1
            if any(pair(x, y) in core for x, y in zip(r, s, strict=True)):
                continue
            assert pair(r[2], s[2]) == "FH"
            missing.add((r, s))
        assert missing == expected
    assert tests == 784


def lists(p):
    # Index 10 on a nonsingleton means a second pool of width one.
    which = [1]*18 + list(map(rule, p["private"]))
    calls = [tuple(w) for policy in p["policies"] for _, j, *w in policy if j >= 0]
    calls.extend(tuple(w) for j, *w in p["closed"])
    fourth = [w for w in calls if len(w) == 4]
    assert all(which[w[2]-1] == 1 for w in fourth)
    physical = {tuple(i if i > 18 else (i-1) % 9 + 1 for i in w) for w in fourth}
    return len(fourth), len(physical), sum(w[3] > 18 for w in physical)


def main():
    closure()
    books()
    print("9 ordered input states and 784 product comparisons")
    old = {a: [i for k in indices for i in doc["factors"][k]]
           for a, indices in aux["atoms"].items()}
    ports = read("ports")
    new = ports["atoms"]
    baseline = points(old)
    current = points(new)
    assert {x: len(y) for x, y in old.items()} == {x: len(y) for x, y in new.items()}
    assert {x for x in keys if baseline[x] != current[x]} == set("ADXY")
    assert list(current.values()) == [(0, 0, 19), (320, 39, 0), (6, 0, 20), (206, 2, 114),
                                     (2, 6, 0), (206, 0, 116), (2, 6, 0), (206, 0, 116),
                                     (212, 0, 136), (206, 2, 133), (206, 2, 114)]
    print("Contact counts", current)
    ref = read("inner")
    for name in ["quartets", "ports", "prices"]:
        p = read(name)
        assert p["quartets"] == 2
        assert p["order"] == ref["order"] and p["closed"] == ref["closed"]
        assert p["private"] == ref["private"]
        if name != "prices":
            assert all(p[k] == ref[k] for k in ("policies", "left", "tags"))
        if name != "quartets":
            assert p["atoms"] == new
        t, s = p["numerator"], ref["numerator"]
        assert t > s >= 3*10**30 and 100*3**99*(t-s) > 10**30
        assert t**100 > s**100 + 10**3000
        print(name, "quartet calls, distinct, private last", lists(p), "increase", t-s)
        ref = p
    print("PASS")


if __name__ == "__main__":
    main()
