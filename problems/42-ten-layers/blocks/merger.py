"""Check the early merger contacts in three-block constructions.

Each block is sorted independently. A merger may start using each completed
output as soon as it becomes available. All steps use ascending physical
comparators after carrying the labels of the exits through the network.
"""
from collections import Counter
from functools import cache
from itertools import combinations, permutations, product
from pathlib import Path
import sys

import contacts


def require(test, reason):
    if not test:
        raise ValueError(reason)


def matchings(ports):
    """Insert the largest label last, either idle or paired with a free port."""
    if not ports:
        yield ()
        return
    for rest in matchings(ports[:-1]):
        yield rest
        used = {v for pair in rest for v in pair}
        for i in ports[:-1]:
            if i not in used:
                yield rest + ((i, ports[-1]),)


def bitset(indices):
    return sum(1 << i for i in indices)


def columns(n):
    return tuple(bitset(x for x in range(1 << n) if x >> i & 1) for i in range(n))


def ranks(n):
    return tuple(bitset(x for x in range(1 << n) if x.bit_count() >= n - i)
                 for i in range(n))


def apply(values, row):
    result = list(values)
    for i, j in row:
        result[i] = values[i] & values[j]
        result[j] = values[i] | values[j]
    return tuple(result)


# Ranks are zero-based in this program. The following pairs of sets give
# the maximal availability at depths three and four, respectively.
FIVE = (({0}, {0, 1, 4}), ({4}, {0, 3, 4}), ({0, 4}, {0, 4}))


def availability():
    goal = ranks(5)
    rows = list(matchings(tuple(range(5))))
    states = {columns(5)}
    for _ in range(3):
        states = {apply(state, row) for state in states for row in rows}

    def known(state):
        return frozenset(i for i in range(5) if state[i] == goal[i])

    profiles = set()
    for state in states:
        start = known(state)
        for row in rows:
            end = known(apply(state, row))
            profiles.add((start & end, end))
    maximal = {(a, b) for a, b in profiles
               if not any((a, b) != (c, d) and a <= c and b <= d
                          for c, d in profiles)}
    require(maximal == {(frozenset(a), frozenset(b)) for a, b in FIVE},
            "five-wire availability")

    # At width seven prescribe the maximum first matching. Three layers are
    # enough to rule in or out every choice before the last gate at rank two.
    goal = ranks(7)[1]
    initial = apply(columns(7), ((0, 1), (2, 3), (4, 5)))
    rows = list(matchings(tuple(range(7))))
    checked = 0
    for second, third in product(rows, repeat=2):
        bits = apply(apply(initial, second), third)
        a = bits[1]
        require(goal != a and goal != (a | bits[0]) and
                all(goal != (a & x) for x in bits[2:]), "seven-wire second rank")
        checked += 1
    require(checked == 53824, "seven-wire count")
    print("Availability verified on five and seven wires.", flush=True)


def move(x, row):
    for i, j in row:
        if (x >> i & 1) > (x >> j & 1):
            x += (1 << j) - (1 << i)
    return x


# Minimal impossible three-list tasks with at most eight keys in each list.
# The numbers index Lists5 in the companion archive.
HARD = {13: (1, 4, 8), 14: (1, 5, 7), 15: (1, 6, 6), 18: (2, 3, 8),
        19: (2, 4, 7), 20: (2, 5, 6), 21: (3, 3, 5), 22: (3, 4, 4)}


MINORS = {
    13: [90, 1458, [118928, 39903, 6653, 1266, 401], "boundary", 5],
    14: [96, 1820, [159447, 33520, 3374, 147], "wire", 7],
    15: [98, 1907, [170634, 27137, 4175], "wire", 1],
    18: [108, 1389, [65666, 7332, 69], "wire", 2],
    19: [120, 1976, [87672, 5330], "wire", 7],
    20: [126, 2373, [98906, 3960], "wire", 7],
    21: [96, 1895, [98799, 8982, 642, 284, 98, 3], "wire", 2],
    22: [100, 2000, [92186, 8100, 253, 84], "boundary", 5],
}


def intervals(groups):
    """One bottom word and three top words, each raising one whole interval."""
    for sizes in HARD.values():
        for spans in sorted(set(permutations(sizes))):
            choices = [range(q, len(g) + 1) for q, g in zip(spans, groups)]
            for ends in product(*choices):
                bottom = sum(bitset(g[r:]) for g, r in zip(groups, ends))
                highs = [bottom | bitset(g[r - q:r])
                         for g, r, q in zip(groups, ends, spans)]
                yield bottom, highs


@cache
def table(ports):
    """One bit for every possible matching on the second set of ports."""
    total = [1, 1]
    for k in range(2, len(ports) + 1):
        total.append(total[-1] + (k - 1) * total[-2])
    n = total[-1]
    masks = {e: bytearray((n + 7) // 8) for e in combinations(ports, 2)}
    count = 0
    for k, row in enumerate(matchings(ports)):
        for e in row:
            masks[e][k // 8] |= 1 << (k % 8)
        count += 1
    require(count == n, "enumerating matchings")
    return (1 << n) - 1, {e: int.from_bytes(b, "little") for e, b in masks.items()}


def opportunities(parts):
    starts = (0, parts[0], parts[0] + parts[1])
    groups = [tuple(range(start, start + s)) for start, s in zip(starts, parts)]
    block = {i: k for k, g in enumerate(groups) for i in g}
    tests = list(intervals(groups))
    source = {sum(bitset(g[k:]) for g, k in zip(groups, zeros))
              for zeros in product(*(range(s + 1) for s in parts))}

    def outer(g, t):
        return sorted(set(g[:t] + g[-t:]))

    if parts == (4, 4, 4):
        # Small control. Only one overlapping matching, at depth three.
        early = ()
        later = tuple(i for g in groups for i in outer(g, 1))
    else:
        early = tuple(i for g in groups for i in outer(g, 2 if len(g) <= 4 else 1))
        later = tuple(i for g in groups for i in outer(g, 1 if len(g) >= 7 else 2))
    full, edges = table(later)
    for row in matchings(early):
        if any(block[i] == block[j] for i, j in row):
            continue
        remaining = full
        after = {move(x, row) for x in source}
        for g in groups:
            if len(g) != 5:
                continue
            used = {i - g[0] for e in row for i in e if i in g}
            allowed = 0
            for before, ready in FIVE:
                if not used <= before:
                    continue
                unused = {g[i] for i in range(5) if i not in ready}
                possible = full
                for (i, j), mask in edges.items():
                    if i in unused or j in unused:
                        possible &= ~mask
                allowed |= possible
            remaining &= allowed
        for bottom, highs in tests:
            base = move(bottom, row)
            sets = [base ^ move(v, row) for v in highs]
            if any(a & b for a, b in combinations(sets, 2)):
                continue
            groups_at = {i: k for k, bits in enumerate(sets)
                         for i in later if bits >> i & 1}
            contact = 0
            for (i, j), mask in edges.items():
                if i in groups_at and j in groups_at and groups_at[i] != groups_at[j]:
                    contact |= mask
            remaining &= contact
            if not remaining:
                break
        if not remaining:
            continue
        # A gate that never exchanges can be dropped. The resulting shorter
        # matching is listed as well, with the same image.
        for (i, j), mask in edges.items():
            if not any((x >> i & 1) > (x >> j & 1) for x in after):
                remaining &= ~mask
        while remaining:
            t = remaining & -remaining
            remaining -= t
            second = tuple(e for e, mask in edges.items() if mask & t)
            yield tuple(sorted(row)), second, {move(x, second) for x in after}


COUNTS = {(2, 8, 8): 0, (3, 7, 8): 0, (4, 6, 8): 212, (4, 7, 7): 0,
          (5, 5, 8): 0, (5, 6, 7): 0, (6, 6, 6): 36}


@cache
def presort(parts):
    """Represent the test set of sorted lists for the native checker.

    These comparisons are only for producing the input words. They do not
    use any of the five layers available to finish the merger.
    """
    rows = [[] for _ in range(max(parts))]
    start = 0
    for width in parts:
        local = [tuple((i, i + 1) for i in range(t % 2, width - 1, 2))
                 for t in range(width)]
        for x in range(1 << width):
            y = x
            for row in local:
                y = move(y, row)
            require(y == (1 << width) - (1 << (width - x.bit_count())),
                    "building sorted lists")
        for t, row in enumerate(local):
            rows[t].extend((start + i, start + j) for i, j in row)
        start += width
    return tuple(tuple(row) for row in rows)


def check_positive(path, parts, time, depth):
    from check import check, read_network
    n = sum(parts)
    rows = read_network(path, n, depth)
    check(n, rows)
    start = 0
    for width in parts:
        stop = start + width
        local = []
        released = set()
        for t, row in enumerate(rows[:time], 1):
            own = []
            for i, j in row:
                left = start <= i < stop
                right = start <= j < stop
                if left and right:
                    require(not released.intersection((i, j)), "using a released output")
                    own.append((i - start, j - start))
                if left != right:
                    released.add(i if left else j)
            local.append(own)
        check(width, local)
        start = stop
    if n == 12:
        exposed = tuple((i, j) for i, j in rows[time - 1] if i // 4 != j // 4)
        eligible = {second for _, second, _ in opportunities((4, 4, 4))}
        require(len(eligible) == 38 and exposed in eligible, "twelve-wire control")


def verify(root, checkpoint):
    """Recover all early contacts, then check every remaining ending."""
    import json

    here = Path(__file__).resolve().parent
    sys.path.insert(0, str(root / "five"))
    sys.path.insert(1, str(root))
    from cases import encode, image as cut_image
    from solve import executable, run
    from support import support

    availability()
    contacts.main()
    check_positive(here / "twelve.txt", (4, 4, 4), 3, 8)
    check_positive(root / "networks/merge18.txt", (9, 9), 7, 11)
    check_positive(here / "eighteen.txt", (6, 6, 6), 5, 11)
    partitions = {(i, j, 18 - i - j) for i in range(1, 9) for j in range(i, 9)
                  if j <= 18 - i - j <= 8}
    require(partitions == set(COUNTS), "partition list")
    stored = json.loads((here / "certificate.json").read_text())
    tasks = []
    images = []
    seen = set()
    for parts, count in COUNTS.items():
        number = 0
        for a, b, image in opportunities(parts):
            k = len(tasks)
            key = (parts, a, b)
            require(key not in seen, "duplicate schedule")
            seen.add(key)
            require(stored[k][:3] == [list(parts), encode(a, 18), encode(b, 18)],
                    "unexpected schedule in certificate")
            tasks.append((18, presort(parts) + (a, b)))
            images.append(sorted(image, key=lambda x: (-x.bit_count(), x)))
            number += 1
        require(number == count, "number of schedules")
        print(parts, number, "schedules to check", flush=True)
    require(len(tasks) == len(stored) == 248, "certificate size")
    with executable() as engine:
        # At width seven a single ordered pair is insufficient for a
        # five-layer completion. Two ordered pairs give a positive control.
        pair = ((0, 1),)
        two = pair + ((2, 3),)
        small = [(7, (pair,)), (7, (two,))]
        before, after = run(engine, small, False)
        require(before == [96, 617, [18880, 180], "boundary", 1], "seven-wire threshold")
        for (_, opening), result in zip(small, (before, after)):
            require(result == support(7, cut_image(7, opening)), "independent seven-wire test")
        from check import check, parse_rows
        ending = (((1, 2), (3, 5), (4, 6)), ((1, 6), (2, 5), (3, 4)),
                  ((0, 4), (1, 3), (2, 6)), ((0, 3), (2, 4), (5, 6)),
                  ((0, 1), (2, 3), (4, 5)))
        require(after[3] == "survived", "positive control")
        lines = [" ".join(f"{i+1},{j+1}" for i, j in row) for row in (two,) + ending]
        check(7, parse_rows(lines, 7, 6))
        labels = [(sum(sizes), presort(sizes)) for sizes in HARD.values()]
        proofs = run(engine, labels, False)
        for index, ((tag, sizes), answer) in enumerate(zip(HARD.items(), proofs)):
            reference = MINORS[tag]
            require(answer == reference and answer[3] in ("wire", "boundary"),
                    f"native list obstruction {sizes}")
            if checkpoint.needed(index):
                # Construct the product of the lists directly as triples of zero counts.
                n = sum(sizes)
                words = []
                for zeros in product(*(range(s + 1) for s in sizes)):
                    x, shift = 0, 0
                    for width, count in zip(sizes, zeros):
                        x |= ((1 << width) - (1 << count)) << shift
                        shift += width
                    words.append(x)
                words.sort(key=lambda x: (-x.bit_count(), x))
                require(support(n, words) == answer, f"Python list obstruction {sizes}")
                checkpoint.save(index)
            print("List obstruction", sizes, answer, flush=True)
        results = run(engine, tasks, False)
    tally = Counter()
    for k, answer in enumerate(results):
        require(answer == stored[k][3:], f"native test {k}")
        require(answer[3] in ("wire", "boundary"), f"incomplete test {k}")
        require(len(images[k]) == answer[0], "cut size")
        if checkpoint.needed(k + len(HARD)):
            require(answer == support(18, images[k]), f"Python test {k}")
            checkpoint.save(k + len(HARD))
        tally[answer[3], len(answer[2]) - 1] += 1
        if (k + 1) % 32 == 0:
            print(f"Verified {k + 1} / {len(tasks)} schedules", flush=True)
    print("Contradictions by type and deletion round", sorted(tally.items()))
    print("Verified all 248 exclusions with the native checker.")
    require(tally == {("wire", 0): 239, ("boundary", 0): 1, ("wire", 1): 8}, "histogram")
