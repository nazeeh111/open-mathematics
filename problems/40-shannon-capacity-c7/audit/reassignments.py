#!/usr/bin/env python3
"""Reconstruct the two reassigned plans and test the new supply orders."""

from collections import Counter
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("assertions required")
sys.path.insert(0, str(Path(__file__).resolve().parent))
import couplings
import paired as p


TREE = "((((((ab)b)b)(ba))(b(ab)))((ba)(a(ba))))"
NEW = {
    495: [1, 0, 6, 8, 13, 40],
    497: [1, 0, 6, 9, 2, 39],
    518: [3, 2, 25, 34, 5, 9],
    520: [1, 0, 6, 9, 2, 39],
    522: [2, 1, 49, 7, 9],
}
# Members of a triple have the same first tag. Their second roles are P,Q,Q.
TRIPLES = [
    (381, 1589, 4197), (410, 1608, 4216),
    (511, 1676, 4284), (513, 1677, 4285),
]


def delta(before, after):
    return {k for k in set(before) | set(after) if before.get(k) != after.get(k)}


def compare_lists(old, new):
    assert delta(old, new) == {"numerator", "x", "u", "policies", "tags",
                               "private", "couplings"}
    assert new["private"] == old["private"] + [TREE] and len(new["private"]) == 31
    p.privates[49] = p.private_tree(TREE)
    assert p.width(49) == 14
    changed = {}
    for a, b in zip(old["couplings"], new["couplings"], strict=True):
        if a == b:
            continue
        assert delta(a, b) == {"query"}
        changed[a["rows"][0]] = b["query"]
    assert changed == NEW
    rows = couplings.data()
    stats = Counter(couplings.check(rows, record) for record in new["couplings"])
    assert stats == {(3, 0): 3, (4, 1): 3, (4, 0): 40}
    parents = Counter()
    for record in new["couplings"]:
        i, j, *labels = record["query"]
        parents.update(k for e, k in enumerate(labels) if k <= 18 and e not in (i, j))
    assert parents == {2: 2, 13: 1}
    print("46 groups, 230 comparisons, five changed lists, parent pools", parents, flush=True)


def added_places(old, new):
    assert delta(old, new) == {"numerator", "x", "u", "policies", "left", "tags", "order"}
    changed = {i for i, (u, v) in enumerate(zip(old["order"], new["order"], strict=True)) if u != v}
    assert changed == {i for triple in TRIPLES for i in triple}

    def tags(i, doc, order):
        _, _, marks, _ = p.rows[i]
        ids = dict(zip(sorted(marks), doc["left"][i], strict=True))
        return [(s, ids[s], marks[s][1]) for s in order]

    def first_difference(a, b):
        for h, (x, y) in enumerate(zip(a, b)):
            if x != y:
                return h if x[:2] == y[:2] else None
        return None

    affected = set()
    for j, abc in enumerate(TRIPLES):
        first, second = (1, 2) if j < 2 else (2, 1)
        pool = j % 2 + 1
        records = []
        for i, block, role in zip(abc, (0, 1, 3), (p.P, p.Q, p.Q), strict=True):
            assert p.rows[i][0] == block
            assert old["order"][i] == [first] and new["order"][i] == [first, second]
            row = tags(i, new, new["order"][i])
            for (s, g, a), k, expected in zip(row, (pool, 18), (p.Q, role), strict=True):
                assert new["policies"][g] == [[p.PD, -1, k]] and a == expected
            records.append(row)
        for i in (1, 2):
            assert first_difference(records[0], records[i]) == 1
            affected.add((abc[0], abc[i]))
    assert len(affected) == 8 and affected <= set(p.remaining_pairs)
    # The order at the changed position cannot be chosen independently.
    def inspect(sort):
        invalid = []
        for a, b in p.remaining_pairs:
            if a not in changed and b not in changed:
                continue
            seq = []
            for i in (a, b):
                order = new["order"][i]
                if sort and i in changed:
                    order = sorted(order)
                seq.append(tags(i, new, order))
            if first_difference(*seq) is None:
                invalid.append((a, b))
        return invalid
    assert not inspect(False)
    failures = inspect(True)
    assert len(failures) == 6 and failures[0] == (510, 511)
    print("eight new second witnesses, sorted-slot failures", len(failures), failures[0], flush=True)


def main():
    prior = p.plans["rebalance"]
    a = p.plans["revised"] = couplings.plan("revised")
    b = p.plans["offers"] = couplings.plan("offers")
    compare_lists(prior, a)
    added_places(a, b)
    bounds = [("revised", 3258852123322, 291, 5879567),
              ("offers", 3258852124626, 295, 5851822)]
    assert prior["numerator"] == 3258852122977 * 10**18
    for name, cutoff, rows, count in bounds:
        plan = p.plans[name]
        t = plan["numerator"]
        u = prior["numerator"]
        assert t == cutoff * 10**18 and 3*p.D < u < t < 4*p.D
        assert (t-u)*100*3**99 > p.D and t**100 > u**100 + p.D**100
        z, j = p.check_plan(name, counts=count, pools=(2, 13), signatures=rows)
        p.finite(z, j, rows)
        prior = plan
    print("PASS reassignments, geometry, exact counts, balances, gains, comparisons and controls")


if __name__ == "__main__":
    main()
