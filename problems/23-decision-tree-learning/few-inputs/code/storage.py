"""Recompute the finite layout, marking and prescription certificates.

The physical bits are edges of K_32,32. Each of the 64 incident lists
is a logical bit. The xor of all logical bits vanishes identically.
"""
from hashlib import sha256
from itertools import combinations, product
import json
from math import comb
from pathlib import Path
import sys


def require(ok, reason="certificate check failed"):
    if not ok:
        raise ArithmeticError(reason)


def compare(script, result):
    dest = Path(script).with_suffix(".json")
    report = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if sys.argv[1:] == ["--record"]:
        dest.write_text(report, encoding="utf-8")
    elif sys.argv[1:]:
        raise SystemExit("Use no arguments to check, or --record to update the reference.")
    require(dest.read_text(encoding="utf-8") == report, "saved certificate mismatch")
    print(dest.name, sha256(report.encode()).hexdigest())


def bits(word):
    while word:
        bit = word & -word
        yield bit
        word ^= bit


def union(rows):
    mask = 0
    for row in rows:
        mask |= row
    return mask


def rank(rows):
    pivots = {}
    for row in rows:
        while row:
            bit = row & -row
            if bit not in pivots:
                pivots[bit] = row
                break
            row ^= pivots[bit]
    return len(pivots)


def mark(rows, pins, d, reverse):
    blocked = pins
    marks = []
    order = list(range(len(rows)))[::(-1 if reverse else 1)]
    while True:
        for j in order:
            if j not in marks and 4*(blocked & rows[j]).bit_count() >= d:
                marks.append(j)
                blocked |= rows[j]
                break
        else:
            return marks, blocked


def peel(rows, blocked, wanted):
    active = list(wanted)
    order = []
    while active:
        for j in active:
            other = union(rows[k] for k in active if k != j)
            free = rows[j] & ~(blocked | other)
            if free:
                order.append((j, free & -free))
                active.remove(j)
                break
        else:
            raise ArithmeticError("no private pivot")
    return order


def apply(rows, order, start, request):
    value = start
    for j, bit in reversed(order):
        if (value & rows[j]).bit_count() % 2 != request[j]:
            value ^= bit
    return value


def pools():
    d, n = 32, 4
    left = [((1 << d)-1) << (d*i) for i in range(d)]
    right = [sum(1 << (d*i+j) for i in range(d)) for j in range(d)]
    rows = left + right
    columns = union(rows)
    require(columns == (1 << (d*d)) - 1)
    require(rank(rows) == 2*d-1, "global dependence")
    require(all(row.bit_count() == d for row in rows))
    counts = []
    for a in range(1, n+1):
        tested = tight = 0
        for chosen in combinations(rows, a):
            size = union(chosen).bit_count()
            require(32*size >= 31*d*a)
            tight += (32*size == 31*d*a)
            require(rank(chosen) == a, "unequal fiber sizes")
            tested += 1
        require(tested == comb(2*d, a))
        counts.append(dict(size=a, tested=tested, tight=tight,
                           common_fiber_log2=d*d-a))
    require(counts[-1]["tight"] > 0)
    # Seven pins in column zero become eight after marking row zero.
    chain = (255 << 1) | sum(1 << (d*i) for i in range(1, 8))
    cases = []
    for pins in (0, 127, 255, chain, chain | (1 << (8*d+8))):
        require(8*pins.bit_count() <= d*n)
        marks, locked = mark(rows, pins, d, False)
        alt, other = mark(rows, pins, d, True)
        require(locked == other and set(marks) == set(alt))
        if pins == chain:
            require(marks == [0, d])
            require(4*(pins & rows[d]).bit_count() < d)
        require(d*len(marks) <= 5*pins.bit_count())
        untouched = [j for j in range(2*d) if j not in marks]
        require(all(4*(rows[j] & locked).bit_count() < d for j in untouched))
        # Exercise every up-to-four subset of a fixed sample of surviving rows.
        sample = [j for j in (0, 1, 2, 7, 8, 31, 32, 33, 39, 40, 63)
                  if j in untouched]
        tests = flips = 0
        for a in range(n+1):
            for wanted in combinations(sample, a):
                order = peel(rows, locked, wanted)
                allowed = union(rows[j] for j in wanted) & ~locked
                for word in product(range(2), repeat=a):
                    req = dict(zip(wanted, word))
                    for x in (0, columns, columns//3, chain):
                        y = apply(rows, order, x, req)
                        require(not ((x ^ y) & ~allowed), "touched a protected bit")
                        require(all((y & rows[j]).bit_count() % 2 == req[j] for j in wanted))
                        require(all((x & rows[j]) == (y & rows[j]) for j in marks))
                        tests += 1
                        flips += (x ^ y).bit_count()
        cases.append(dict(pins=pins.bit_count(), marks=marks,
                          locked=locked.bit_count(), prescriptions=tests, flips=flips))
    # A repeated row makes the simultaneous prescription (0,1) impossible.
    require(rank([rows[0]]*2) == 1)
    return dict(physical=d*d, logical=2*d, rank=rank(rows),
                expansion=counts, edits=cases)


def hall():
    """All triples of partitions into two 4-sets on eight labelled items.

    No subset of size <= 3 can fail. A size four set fails precisely
    when all four items are together in all three partitions.
    """
    parts = [1 | sum(1 << i for i in c) for c in combinations(range(1, 8), 3)]
    forced = allowed = checked = 0
    for triple in product(parts, repeat=3):
        bad = 0
        for group in (triple[0], 255 ^ triple[0]):
            # All other four-sets already see both first-partition names.
            names = [[2*j+int(bool(bit & half)) for j, half in enumerate(triple)]
                     for bit in bits(group)]
            near = len(set(i for row in names for i in row))
            match = {}

            def extend(k, seen):
                for i in names[k]:
                    if i in seen:
                        continue
                    seen.add(i)
                    if i not in match or extend(match[i], seen):
                        match[i] = k
                        return True
                return False

            ok = all(extend(k, set()) for k in range(4))
            require(ok == (near >= 4))
            checked += 1
            bad += int(not ok)
        forced += int(bad > 0)
        allowed += int(bad == 0)
    require(forced == len(parts) and allowed+forced == len(parts)**3)
    return dict(triples=len(parts)**3, matched_triples=allowed,
                defective_triples=forced, explicit_matching_checks=checked)


if __name__ == "__main__":
    data = dict(pools=pools(), hall=hall())
    print(sum(t["tested"] for t in data["pools"]["expansion"]), "row sets,",
          sum(t["prescriptions"] for t in data["pools"]["edits"]), "prescriptions")
    compare(__file__, data)
