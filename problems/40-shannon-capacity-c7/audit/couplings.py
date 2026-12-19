#!/usr/bin/env python3
"""Check the four-row groups without using a policy generator.

This verifies the heads, role partition, comparison graph within each
group, and location of every parent entry. The full checks between
groups and with other rows are in the two geometric replays.
"""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import gzip
import json

ROOT = Path(__file__).resolve().parents[1]
M = ROOT / "matching"


def plan(label):
    return json.loads((M / (label + "-plan.json")).read_bytes())


def data():
    path = ROOT / "marks" / "ingredients.json.gz"
    spec = json.loads(
        gzip.decompress(path.read_bytes()) if path.exists()
        else (ROOT / "marks" / "ingredients.json").read_bytes()
    )
    edits = {(s,x): y for s,x,y in json.loads((M / "slots.json").read_bytes())}
    # Walk every product in the slot. Leave a sum opaque, so an inactive
    # secondary position must already be free in the original grammar.
    words = []
    for op,*w in spec["grammar"]:
        if op == "x":
            u,v = w
            atom = words[u] + words[v]
        elif op == "+":
            fragment = [words[i] for i in w]
            assert not any(s.startswith("mark") for f in fragment for s,k in f)
            n, = {sum(k for s,k in f) for f in fragment}
            atom = [("other", n)]
        else:
            k, = w
            atom = [(op, 1 if op == "seed" else k)]
        words.append(atom)
    rows = []
    for b,part in enumerate(spec["blocks"]):
        for _,triple,_ in part:
            factors = [words[edits.get((j,x), x)] for j,x in enumerate(triple)]
            assert [sum(d for op,d in f) for f in factors] == [7,13,10]
            assert all(not o.startswith("mark") for f in factors for o,d in f[1:])
            rows.append((b, tuple(f[0] for f in factors)))
    assert len(rows) == 6329
    return rows


def check(rowdata, rec):
    s,t = rec["slots"]
    assert sorted([s,t]) == [1,2]
    j,k,*b = rec["query"]
    assert j != k and 0 <= j < len(b) <= 4 and 0 <= k < len(b)
    assert all(1 <= b[e] <= 9 for e in (j,k))
    # Use the order of the joint word for roles and for the list of
    # parent entries, even if both orders differ from physical slot order.
    active = [e for e,w in enumerate(b) if w <= 18]
    parent = [i for i in active if i not in (j,k)]
    assert len(parent) <= 1
    rows = rec["rows"]
    assert len(rows) == len(set(rows)) == 4
    table = {}
    for r in rows:
        u,heads = rowdata[r]
        assert not heads[0][0].startswith("mark")
        (a,d),(c,e) = heads[s],heads[t]
        assert (d,e) == (b[j],b[k])
        assert (a,c) in [("markP","*"),("markQ","markP"),("markQ","markQ")]
        pattern = (a[-1], c[-1])
        table[r] = u,pattern
    assert sorted(table.values()) == [(0,("P","*")),(0,("Q","P")),
                                      (1,("Q","Q")),(3,("Q","Q"))]
    allowed = {pat:set() for _,pat in table.values()}
    for v in product("PQ",repeat=len(active)):
        h = dict(zip(active,v,strict=True))
        match, = [pat for pat in allowed
                  if pat[0] == h[j] and pat[1] in ("*",h[k])]
        allowed[match].add(v)
    assert [len(allowed[p]) for p in [("P","*"),("Q","P"),("Q","Q")]] == [
        2 << len(parent), 1 << len(parent), 1 << len(parent)]
    cases = Counter()
    for r,h in combinations(rows,2):
        (i,x),(l,y) = table[r],table[h]
        if {i,l} == {1,3}:
            assert x == y and i != l
            continue
        assert allowed[x].isdisjoint(allowed[y])
        loc, = [i for i in (0,1) if {x[i],y[i]} == {"P","Q"}]
        cases[loc] += 1
    assert cases == {0:3,1:2}
    return len(b), len(parent)


def main():
    rows = data()
    base = plan("products")
    first = plan("paired")
    last = plan("rebalance")
    assert {k for k in set(first) | set(base) if first.get(k) != base.get(k)} == {
        "numerator","x","u","couplings"}
    assert all(rec in last["couplings"] for rec in first["couplings"])
    for obj, expected in [(first,{(3,0):3,(4,0):30}),
                          (last,{(3,0):3,(4,0):39,(4,1):4})]:
        for key in ("refinement","atoms","order","private","closed","quartets"):
            assert obj[key] == base[key]
        groups = obj["couplings"]
        seen = [r for rec in groups for r in rec["rows"]]
        assert len(seen) == len(set(seen))
        result = Counter(check(rows,g) for g in groups)
        assert result == expected
        print(len(groups), "groups", len(seen), "rows", 5 * len(groups), "comparisons", result)
    rec, = [a for a in last["couplings"] if 495 in a["rows"]]
    assert rec == dict(rows=[495,496,1664,4272], slots=[2,1], query=[1,0,6,8,3,39])
    assert rows[495][1][1:] == (("*",6),("markP",8))
    # Omitting the placement of the primary width or losing the free
    # prefix cannot be justified by the original joint word.
    for attempt in [dict(rec,slots=[1,2]),dict(rec,query=[1,0,7,8,3,39])]:
        try:
            check(rows,attempt)
        except AssertionError:
            continue
        raise AssertionError("bad example accepted")
    for a,b in [(base, first),(first,last)]:
        assert b["numerator"]**100 > a["numerator"]**100 + 10**3000
    print("PASS location, cases, ordered entries, group comparisons and controls")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    main()
