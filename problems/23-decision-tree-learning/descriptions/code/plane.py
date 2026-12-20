"""Finite, scaled instances of the guard and suffix constructions.

The incidence example reuses a checked local table on every auxiliary
group, with disjoint bit ranges. It checks the finite conditions at the
full degree cutoff. Its private suffix intervals deliberately use more
bits than the asymptotic reduction. A separate test computes the actual
overlapping suffix choices by conditional expectation on a small pool.
"""
from itertools import combinations, product
from math import comb
import json


def ensure(ok, *witness):
    if not ok:
        raise ValueError(witness)


def beats(u, v):
    a, i = divmod(u, 3)
    b, j = divmod(v, 3)
    return (j-i) % 3 == 1 if i != j else (b-a) % 3 == 1


def out(u):
    return {v for v in range(9) if beats(u, v)}


def guard_system():
    # The projective plane over the two-element field. The 1-dimensional
    # subspaces are named by their nonzero vectors.
    points = range(1, 8)
    lines = {l: [x for x in points if not (x & l).bit_count() % 2] for l in points}
    stars = {x: [l for l in points if x in lines[l]] for x in points}
    ensure(all(len(z) == 3 for z in (*lines.values(), *stars.values())))
    ensure(all(len(set(a) & set(b)) == 1 for a, b in combinations(lines.values(), 2)))
    ensure(all(beats(i, j) != beats(j, i) for i, j in combinations(range(9), 2)))
    for part in range(3):
        for forbidden in range(9):
            count = sum(u != forbidden and forbidden not in out(u)
                        for u in range(3*part, 3*part+3))
            ensure(8*count >= 3)
    guards = {}
    for line, points_on_line in lines.items():
        candidates = []
        universe = set()
        # A smaller deterministic menu than the full set of candidate
        # guards. Search it explicitly, checking the local obligations.
        for labels in product(range(3), repeat=3):
            for blanks in product(range(4), repeat=3):
                pins = {}
                for x, phase, skip in zip(points_on_line, labels, blanks):
                    u = 3*stars[x].index(line) + phase
                    for slot in range(4):
                        if slot == skip:
                            continue
                        base = ((x-1)*4+slot)*9
                        pins[base+u] = 0
                        for v in out(u):
                            pins[base+v] = 1
                ensure(len(pins) == 45)
                universe.update(pins)
                candidates.append((labels, pins))
        ensure(len(universe) == 3*4*9)
        used = set()
        for e in range(2):
            remaining = set(universe)
            for index in range(4):
                labels, pins = min((entry for entry in candidates if entry[0] not in used),
                                   key=lambda x: sum(i in remaining for i in x[1]))
                used.add(labels)
                guards[e, line-1, index] = pins
                remaining.intersection_update(pins)
            ensure(not remaining, line, e, remaining)
    for a, b in combinations(guards.values(), 2):
        ensure(any(a[i] != b[i] for i in a.keys() & b.keys()))
    # One group of load at most two always has some line of load
    # at most one. Check every pair of points including repetitions.
    ensure(all(min(sum(x in line for x in pair) for line in lines.values()) <= 1
               for pair in product(points, repeat=2)))
    return guards


def scaled():
    guards = guard_system()
    groups, width = 32768, 32768
    slots = 7*4*9
    outcomes = 8
    prefixes = groups*7*4
    pbits = (prefixes-1).bit_length()
    abits = pbits + 6
    front = 1 + abits + 45
    tail = width - front
    count = 2*prefixes*outcomes
    address_end = 2+2*abits
    suffix_start = address_end + groups*slots
    dimension = suffix_start + count*tail
    # Supports meet only in the short part. The suffixes are private
    # fixed-length intervals, disjoint by their computed offsets.
    ensure(256*front <= width and 4*count <= 2**(width//3))
    ensure(8*(1+abits+9) <= width)
    ensure(2*width//groups == 2 and outcomes-2 >= 3)
    ensure(all(len(pins) == 45 for pins in guards.values()))
    # Hence any 2*width raw positions missing a base row and its
    # address leave a group of load ≤2, and a line with load ≤1.
    # The guard check above gives an avoiding prefix. At most two of
    # its eight suffix intervals are hit by those two positions.
    def prefix(group, line, index):
        return (group*7+line)*4+index

    def labels(e, word):
        pref, last = divmod(word, outcomes)
        if pref >= prefixes:
            return None
        group, rem = divmod(pref, 28)
        line, index = divmod(rem, 4)
        start = suffix_start + (e*prefixes*outcomes + word)*tail
        return (address_end + group*slots, guards[e, line, index],
                range(start, start+tail))

    def plant(e, word):
        data = {e: 1-e}
        first, last = divmod(word, 8)
        addr = 2+abits*e
        for i in range(pbits):
            data[addr+i] = (first >> i) & 1
        for i in range(3):
            data[addr+pbits+2*i] = (last >> i) & 1
            data[addr+pbits+2*i+1] = 1-((last >> i) & 1)
        v = labels(e, word)
        if v is not None:
            off, rules, end = v
            ensure(end.stop <= dimension)
            data.update({off+i: b for i, b in rules.items()})
            ensure(len(data) + len(end) == width)
        # Unlisted positions are one, including the suffix.
        return data

    def oracle(data):
        read = lambda i: data.get(i, 1)
        value = 0
        for e in range(2):
            if read(e) != 1-e:
                continue
            addr = 2+e*abits
            first = sum(read(addr+i) << i for i in range(pbits))
            pairs = [(read(addr+pbits+2*i), read(addr+pbits+2*i+1)) for i in range(3)]
            if any(a == b for a, b in pairs):
                continue
            word = first*8 + sum(a << i for i, (a, _) in enumerate(pairs))
            triple = labels(e, word)
            if triple is None:
                continue
            off, g, end = triple
            if all(read(off+i) == b for i, b in g.items()) and all(map(read, end)):
                value ^= 1
        return value

    a = prefix(0, 0, 2)*8
    b = prefix(groups-1, 6, 3)*8+7
    first = plant(0, a)
    last = plant(1, b)
    last[0] = 0
    both = first | plant(1, b)
    samples = [oracle(first), oracle(last), oracle(both)]
    for e, word in enumerate([a, b]):
        data = dict(both)
        end = labels(e, word)[2]
        data[end[-1]] = 0
        samples.append(oracle(data))
        data = dict(both)
        i = next(iter(labels(e, word)[1])) + labels(e, word)[0]
        data[i] ^= 1
        samples.append(oracle(data))
    samples.append(oracle(plant(0, prefixes*outcomes)))
    for value in (0, 1):
        invalid = dict(first)
        invalid[2+pbits] = invalid[2+pbits+1] = value
        samples.append(oracle(invalid))
    ensure(samples == [1, 1, 0, 1, 1, 1, 1, 0, 0, 0], samples)
    return {"base_rows": 2, "auxiliary_groups": groups, "guards_per_group": len(guards),
            "guard_conflicts_per_group": comb(len(guards), 2), "prefix_bits": pbits, "digit_width": 2,
            "valid_prefixes_per_row": prefixes, "width": width,
            "raw_dimension_by_interval_count": dimension, "full_terms": count,
            "maximum_possible_intersection": front,
            "tested_budget": 2*width, "untouched_extensions_guaranteed": outcomes-2,
            "oracle_answers": samples}

def suffixes():
    N, width, cutoff = 24, 4, 3
    # Cover all pairs in each batch. Every single bit lies in a pair.
    needs = [set(p) for p in combinations(range(N), 2)]
    old = []
    sizes = []
    checks = 0

    def total(fixed, rest, todo):
        """Sum the integer score over all fixed-size completions."""
        left = width - len(fixed)
        good = sum(comb(len(rest - s), left) for s in todo if not fixed & s)
        bad = 0
        for s in old:
            matches = len(fixed & s)
            k = len(rest & s)
            bad += sum(comb(k, j)*comb(len(rest)-k, left-j)
                       for j in range(max(0, cutoff-matches), left+1))
        return good - (1+len(todo))*bad

    for batch in range(3):
        todo = list(needs)
        counts = [len(todo)]
        for turn in range(5):
            fixed, rest = set(), set(range(N))
            base = total(fixed, rest, todo)
            # Independent brute-force verification of the conditional sum.
            if turn == 0 or batch == 0:
                verify = 0
                for v in combinations(rest, width):
                    trial = set(v)
                    verify += sum(trial.isdisjoint(s) for s in todo)
                    verify -= (1+len(todo))*sum(len(trial & s) >= cutoff for s in old)
                ensure(base == verify)
                checks += 1
            for i in range(N):
                before = total(fixed, rest, todo)
                rest.remove(i)
                left = width-len(fixed)
                yes = total(fixed | {i}, rest, todo) if left else 0
                no = total(fixed, rest, todo) if left <= len(rest) else 0
                ensure(before == yes+no)
                if left and (left > len(rest) or
                             yes*comb(len(rest), left) >= no*comb(len(rest), left-1)):
                    fixed.add(i)
            ensure(len(fixed) == width and all(len(v & fixed) < cutoff for v in old))
            ensure(comb(N, width)*total(fixed, rest, todo) >= base)
            old.append(fixed)
            todo = [s for s in todo if s & fixed]
            counts.append(len(todo))
        ensure(not todo, counts)
        sizes.append(counts)
    ensure(len(old) == 15)
    return {"initial_score_brute_force_checks": checks,
            "uncovered_pairs_by_batch": sizes,
            "worst_intersection": max(len(x & y) for x, y in combinations(old, 2)),
            "fewest_avoiding_extensions": min(sum(s.isdisjoint(v) for v in old) for s in needs),
            "selected": [sorted(v) for v in old]}


if __name__ == "__main__":
    print(json.dumps({"plane": scaled(), "pool": suffixes()}, indent=2, sort_keys=True))
