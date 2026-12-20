"""Finite examples for the common-bit schedule and recursive continuation.

Adapted from the independent Codex review of Theorem 11.7. The first
test uses two actual menus and a small artificial matching problem.
The second builds and decodes a short continuation from four actual
partial words. Neither example represents the full witness.
"""

import gzip
import json
from collections import Counter
from fractions import Fraction as Q
from itertools import permutations, product
from math import comb, factorial, prod
from pathlib import Path

if not __debug__:
    raise RuntimeError("assertions required")
ROOT = Path(__file__).resolve().parents[1]


def schedule_test():
    plan = json.loads((ROOT / "matching/phased-plan.json").read_bytes())
    variable = [i for i, x in enumerate(plan["policies"]) if len(x) > 1]

    def menu(g, b):
        return [Q(n, 10**42) for n in plan["phases"][b][1][variable.index(g)]]

    a, r = ([menu(g, b) for b in (0, 1)] for g in (35, 87))

    # Each step has two children. Each consumes one P and one Q in the same pool.
    # They reserve the first three remaining places. Child 1 releases the first,
    # child 2 reuses it. The order of later availability depends on the first use.
    def step(previous_second):
        ways = Counter()
        for absent in range(4):
            names = (
                [i for i in range(4) if i != absent]
                + [previous_second]
                + ["u", "v", "w"]
            )
            for p in permutations(names):
                left = list(p)
                who = {}
                for take, labels in (((1, 2), "PQ"), ((0, 2), "QP")):
                    reserve = left[:3]
                    for i, role in zip(take, labels, strict=True):
                        target = reserve[i]
                        assert target not in who
                        who[target] = role
                        left.remove(target)
                if set(left) != {"u", "v", "w"} or who[previous_second] != "Q":
                    continue
                batch = tuple(who.get(i, "") for i in range(4))
                assert Counter(batch) == Counter(["P", "P", "Q", ""])
                ways[batch] += 1
        return ways

    first = step("substitute")
    second = {i: step(("second", i)) for i in range(4)}
    assert len(first) == 12 and set(first.values()) == {24}
    assert all(first == other for other in second.values())
    hyper = Q(comb(3, 1), comb(7, 3) * comb(4, 2))
    assert Q(sum(first.values()), 4 * factorial(7)) == hyper == Q(1, 70)

    def assign(s, i):
        assert s[i] == "P"
        return tuple(v + "Q" if j == i else v for j, v in enumerate(s))

    paths = Counter()
    for u, n in first.items():
        for i in range(4):
            if u[i] != "P":
                continue
            for v, m in second[i].items():
                # Last batch has a fixed second choice. No extra choice at its end.
                s = assign(u, i) + assign(v, v.index("P"))
                assert Counter(s) == Counter({"": 2, "P": 2, "Q": 2, "PQ": 2})
                paths[s] += n * m
    assert Q(sum(paths.values()), factorial(7) ** 2) == 4 * 8 * hyper**2
    print(
        "ordered two-step states, passing path count, hyper per step",
        len(paths),
        sum(paths.values()),
        hyper,
    )
    # Each batch has exactly one copy of each full signature, and the proposal counts require
    # one copy per signature and phase in total. Slot 1 and slot 2 use distinct policy 35
    # entries. Just the P-only signatures additionally test policy 87 on the other side.
    sigs = ["", "P", "Q", "PQ"]
    actual = {}
    for s, b in product(sigs, range(2)):
        z = Q()
        for f, g, x in product(range(2), range(2), range(4)):
            if s and f != 0 or len(s) == 2 and g != 0 or s == "P" and x != b:
                continue
            z += a[b][f] * a[b][g] * r[b][x]
        actual[s, b] = z
        assert z == a[b][0] ** len(s) * (r[b][b] if s == "P" else 1)
    assert actual["", 0] == actual["", 1] == 1
    direct = Q()
    accepted = 0
    for s, w in paths.items():
        for bits in product(range(2), repeat=8):
            if any(bits[s.index(sig)] == bits[4 + s[4:].index(sig)] for sig in sigs):
                continue
            accepted += 1
            direct += w * prod(
                actual[sig, bit] for sig, bit in zip(s, bits, strict=True)
            )
    direct /= factorial(7) ** 2 * 2**8
    closed = (
        4 * 8 * hyper**2 * prod(2 * Q(actual[s, 0] * actual[s, 1], 4) for s in sigs)
    )
    assert direct == closed and direct > 0 and accepted == 16 * len(paths)
    assert closed != 4 * 8 * hyper**2 * prod(
        2 * Q(actual[s, 0] * actual[s, 1], 1 if not s else 4) for s in sigs
    )
    print(
        "common phase schedule, all unused instructions integrated, number of balanced bit patterns on paths",
        accepted,
    )

    assert sum(paths.values()) == 165888 and accepted == 4608
    # The joint test in the manuscript uses two distinct physical addresses.
    assert plan["left"][178] == [35] and plan["tags"][236] == [87]
    assert a[0][0] == 1 and r[1][0] == 0
    joint = sum(a[b][0] * r[b][0] for b in (0, 1)) / 2
    independent = (a[0][0] + a[1][0]) * (r[0][0] + r[1][0]) / 4
    assert joint == Q("0.209304687866162") / 2 > independent
    print("PASS schedule mean and conditional probability at rows 178 and 236", joint)


def continuation_test():
    source = ROOT / "marks/ingredients.json"
    db = json.loads(
        source.read_bytes()
        if source.exists()
        else gzip.decompress(source.with_suffix(".json.gz").read_bytes())
    )

    def entry(k):
        if k == 217:
            return (None,) * 5
        v = db["factors"][k][0]
        a, b, c, d, e = [v // (7**i) % 7 for i in range(5)]
        return (a, (2 - c) % 7, e, b, (2 - d) % 7)

    def dist(u, v):
        return any(
            x is not None and y is not None and (x - y) % 7 in (2, 3, 4, 5)
            for x, y in zip(u, v, strict=True)
        )

    example = []
    for n in range(4):
        row = next(w for w in db["side"]["9"] if w.count(217) == n)
        partial = sum((entry(i) for i in row), ())
        assert all(dist(partial, other) for other in example)
        example.append(partial)
    length = 45
    cost = [sum(v is not None for v in row) for row in example]
    assert cost == [45, 40, 35, 30]
    target = 180
    t = Q(101, 100)
    W = sum(t ** (-a) for a in cost)
    assert W > 1
    H = []
    for j in range(target + 1):
        H.append(1 if j < length else sum(H[j - a] for a in cost))
        assert H[j] >= t ** (j - length) * W ** (j // length)

    def encode(j, rank):
        slots = list(range(j))
        word = [0] * j
        while len(slots) >= length:
            for c, p in zip(cost, example, strict=True):
                group = H[len(slots) - c]
                if rank >= group:
                    rank -= group
                    continue
                chosen = [i for i, v in enumerate(p) if v is not None]
                for i in chosen:
                    word[slots[i]] = p[i]
                slots = [
                    pos for i, pos in enumerate(slots) if i >= length or p[i] is None
                ]
                break
            else:
                raise AssertionError("rank")
        assert rank == 0
        return tuple(word)

    def recover(word):
        rank = 0
        while len(word) >= length:
            fit = [
                all(x is None or x == y for x, y in zip(p, word[:length], strict=True))
                for p in example
            ]
            assert sum(fit) == 1
            i = fit.index(True)
            rank += sum(H[len(word) - k] for k in cost[:i])
            word = tuple(
                x for j, x in enumerate(word) if j >= length or example[i][j] is None
            )
        assert not any(word)
        return rank

    out = [encode(target, i) for i in range(H[target])]
    assert all(len(w) == target and recover(w) == i for i, w in enumerate(out))
    assert len(set(out)) == len(out)
    masks = []
    for col in zip(*out, strict=True):
        occur = [0] * 7
        for i, x in enumerate(col):
            occur[x] |= 1 << i
        masks.append([occur[x - 1] | occur[x] | occur[(x + 1) % 7] for x in range(7)])
    for i, w in enumerate(out):
        live = (1 << len(out)) - 1
        for x, col in zip(w, masks, strict=True):
            live &= col[x]
        assert live == 1 << i
    print(
        "rank/inverse and all-pairs separation",
        target,
        len(out),
        len(out) * (len(out) - 1) // 2,
        "rate-test floor + 1",
        int(t**target) + 1,
    )

    assert len(out) == 361 and comb(len(out), 2) == 64980
    print("PASS rank and inverse for all members")


if __name__ == "__main__":
    schedule_test()
    continuation_test()
