"""The two locks, recovered using ordinary yes/no membership queries."""

import json
from fractions import Fraction
from functools import cache
from pathlib import Path
from groups import bits, cube, learn, predict, switch_list
from sys import argv

FULL, LEFT, RIGHT, GOLD = 127, 71, 120, 64


def locks(x):
    left = ((x & 7).bit_count() >= 2) or ((x & GOLD) and (x & 1))
    right = ((x & 56).bit_count() >= 2) or ((x & GOLD) and (x & 8))
    return int(bool(left and right))


def relabel(x, order):
    return sum(1 << j for i, j in enumerate(order) if x >> i & 1)


def summary(node, used=0):
    if isinstance(node, int):
        assert node in (0, 1)
        return 1, 0
    i, l, h = node
    assert i in bits(FULL ^ used)
    ll, ld = summary(l, i | used)
    hl, hd = summary(h, i | used)
    return ll + hl, 1 + max(ld, hd)


def optimum(row):
    # Independent exhaustive minimum-leaf recurrence on all split choices.
    @cache
    def search(words):
        if len({row[x] for x in words}) == 1:
            return 1
        return min(search(tuple(x for x in words if not x & i)) +
                   search(tuple(x for x in words if x & i))
                   for i in bits(FULL)
                   if any((x ^ words[0]) & i for x in words))
    return search(tuple(range(128)))


def run():
    table = tuple(locks(x) for x in cube(FULL))
    assert sum(table) == 41
    assert sum(table[:64]) == 16 and sum(table[64:]) == 25
    assert all(table[x] <= table[x | i] for x in cube(FULL) for i in bits(FULL))
    paired = [x for x in range(64) if table[x] != table[x | GOLD]]
    influences = [sum(table[x] != table[x ^ i] for x in cube(FULL))//2
                  for i in bits(FULL)]
    assert influences == [23, 13, 13, 23, 13, 13, 9]
    print("open without H", sum(table[:64]), "with H", sum(table[64:]), "out of 64")
    print("low words changed by H", paired)
    print("changed pairs in A B C D E F H order", influences)
    assert switch_list(FULL, locks, 4, 9, 7) == frozenset(bits(FULL))
    reports = []
    for group in (LEFT, RIGHT):
        outside = FULL ^ group
        live = [x for x in cube(outside)
                if group in switch_list(group, lambda w: locks(w | x), 4, 0, 7)]
        # One isolated key D (respectively A) gives the same support with
        # a different rule. A matching support alone cannot certify a split.
        isolated = outside & -outside
        genuine = [x for x in cube(outside) if x.bit_count() >= 2]
        assert set(live) == {isolated, *genuine}
        assert sum(locks(isolated | y) for y in cube(group)) == 5
        live = genuine
        cols = [tuple(locks(x | y) for y in cube(group)) for x in live]
        assert len(set(cols)) == 1 and sum(cols[0]) == 9
        reports.append(live)
        print("gate table on", group, "at", live, "different rule at", isolated)
    least = optimum(table)
    assert least == 23
    for order in ((0,1,2,3,4,5,6), (6,5,0,1,2,4,3)):
        log = []
        def oracle(x):
            log.append(x)
            return table[relabel(x, order)]

        out = learn(7, 31, Fraction(1,8), oracle, width=4, rank=2, degree=1)
        assert len(log) == out.queries <= 8*31
        assert len(out.certificates) <= least
        for sign, mask in out.certificates:
            assert all(table[relabel(x, order)] == sign
                       for x in cube(FULL) if x & mask == sign*mask)
        assert all(predict(out.tree, x) == table[relabel(x, order)] for x in cube(FULL))
        assert summary(out.tree) == (out.leaves, out.depth) == (least, 7)
        assert out.estimated_error == 0
        print("order", order, "queries", len(log), "extrema", len(out.certificates),
              "faces", out.faces, "leaves", out.leaves, "errors 0")
        if order == tuple(range(7)):
            data = {"tree": out.tree, "pairs": paired, "exteriors": reports,
                    "queries": len(log), "leaves": out.leaves}
    return data


if __name__ == "__main__":
    assert __debug__
    data = run()
    source = "const locksData = " + json.dumps(data, separators=(",", ":")) + ";\n"
    target = Path(__file__).resolve().parents[1] / "locks" / "data.js"
    if argv[1:] == ["--write"]:
        target.parent.mkdir(exist_ok=True)
        target.write_text(source, encoding="utf-8")
    else:
        assert not argv[1:]
    assert target.read_text(encoding="utf-8") == source
    print("interactive tree verified")
