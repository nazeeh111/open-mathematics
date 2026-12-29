"""Independent small tests for the threshold at half the row-pair size.

Run python3 -BO half.py. No dependencies outside this directory.
Coordinates of a block start at zero. The first position has color 1.
"""
import argparse
from collections import Counter
from itertools import combinations, product
import json
from math import comb
from pathlib import Path
from random import Random
import re

from uniform import EDGES, INDEX, SOURCE, bits, decode, encode, require


def scan(blocks, index, start):
    """Actual answer routine. Retrieve an edge bit only in the charged line."""
    probes = 0
    for j, block in enumerate(blocks):
        if j == index:
            continue
        changes = 0
        for pos in range(len(block)):
            color = (pos + 1) % 2
            if start == color:
                continue
            probes += 1
            if block[pos]:
                start = color
                changes += 1
                if changes > index:
                    return 0, probes, True
    return start, probes, False


def words(blocks):
    """The full graph, used only to predict the scan's behavior in the test."""
    return [tuple((j+1) % 2 for j, bit in enumerate(block) if bit) for block in blocks]


def describe(hits):
    occupied = [j for j, row in enumerate(hits) if row]
    if not occupied:
        return None
    counts = [sum(a != b for a, b in zip(row, row[1:])) for row in hits]
    j = max(occupied, key=counts.__getitem__)
    k = occupied[-1]
    return counts[j], j, k, hits[k][-1]


def check_block_case(blocks, stats):
    n, m = sum(map(len, blocks)), len(blocks)
    require(n >= 2*m**3 and min(map(len, blocks)) >= n//m, "budget hypotheses")
    w = words(blocks)
    data = describe(w)
    exceptions = set()
    for i in range(m):
        for start in (0, 1):
            val, cost, stop = scan(blocks, i, start)
            require(4*m*cost + n <= 2*m*n, "half budget")
            stats["max_probes"] = max(stats["max_probes"], cost)
            stats["early_exits"] += stop
            stats["runs"] += 1
            # A second computation processes all positive entries, including
            # skipped ones. It never consults the actual list of probes.
            state = start
            overflow = False
            for j, hit in enumerate(w):
                if j == i or not hit:
                    continue
                turns = sum(a != b for a, b in zip((state,) + hit, hit))
                if turns > i:
                    overflow = True
                    break
                state = hit[-1]
            require((val, stop) == (0 if overflow else state, overflow), "word replay")
            if data is None:
                require(val == start, "empty graph")
                continue
            c, j, k, v = data
            if val != v*(i > c):
                require(i in {j, k, c}, "unlisted exception")
                exceptions.add(i)
    stats["max_exceptions"] = max(stats["max_exceptions"], len(exceptions))
    stats["graphs"] += 1


def realize(row, length):
    """Embed any short hit word from the picture in the alternating positions."""
    block = [0]*length
    pos = 0
    for color in row:
        pos += ((pos+1) % 2 != color)
        block[pos] = 1
        pos += 1
    return tuple(block)


def named_figure(source, name):
    found = [s for s in source.split(r"\begin{figure}")[1:]
             if (r"\label{fig:" + name + "}") in s.split(r"\end{figure}")[0]]
    require(len(found) == 1, name)
    return found[0].split(r"\end{figure}")[0]


def example(source):
    tex = named_figure(source, "omission")
    row_data, = re.findall(r"\\j/\\word/\\changes in \{(.*?)\}\{", tex)
    blocks = []
    for entry in row_data.split(","):
        index, word, count = entry.split("/")
        require(int(index) == len(blocks), "block order in picture")
        row = tuple(map(int, word)) if word != r"{\varnothing}" else ()
        require(int(count) == sum(x != y for x, y in zip(row, row[1:])), "word changes")
        blocks.append(realize(row, 36))
    c, j, k, v = describe(words(blocks))
    require((j, c, k, v) == (1, 2, 3, 1), "three exceptions")
    table, = re.findall(r"\\j/\\estimate/\\answer in \{(.*?)\}\{", tex)
    trace = []
    for entry in table.split(","):
        i, estimate, shown = map(int, entry.split("/"))
        value, cost, stopped = scan(blocks, i, i.bit_count() % 2)
        require(value == shown and estimate == v*(i > c), "printed predictions")
        trace.append([i, value, cost, stopped])
    require(len(trace) == len(blocks) == 4, "figure dimensions")
    require([i for i, a, _, _ in trace if a != v*(i > c)] == [j, c, k], "exceptions")
    return trace


def scan_tests():
    small = Counter()
    for x in bits(16):
        check_block_case((x[:8], x[8:]), small)
    require(small["graphs"] == 65536 and small["max_probes"] == 5, "small grid")
    square = Counter()
    representatives = [realize((), 36)] + [
        realize(tuple((a+j) % 2 for j in range(length)), 36)
        for a in (0, 1) for length in range(1, 6)]
    for blocks in product(representatives, repeat=4):
        check_block_case(blocks, square)
    require(square["max_exceptions"] == 3, "attained number")
    other = Counter()
    rng = Random(512)
    for h in (5, 9, 13, 35, 93):
        n = h*h
        for m in (2, 4, 8, 16):
            if 2*m**3 > n:
                continue
            for t in range(20):
                blocks = [tuple(rng.randrange(1+t) == 0 for _ in range(n//m + (j < n % m)))
                          for j in range(m)]
                check_block_case(blocks, other)
    return {"h4": dict(small), "h12": dict(square), "unequal": dict(other)}


def tables(n, depth):
    """All truth tables of depth at most depth, encoded by output bits."""
    all_bits = (1 << (1 << n)) - 1
    pool = {0, all_bits}
    for _ in range(depth):
        nxt = set()
        for i in range(n):
            ones = sum(1 << v for v in range(1 << n) if v & (1 << i))
            left = {f & (all_bits ^ ones) for f in pool}
            right = {f & ones for f in pool}
            nxt.update(a | b for a in left for b in right)
        pool = nxt
    return pool


def singleton_pairs():
    n = 4
    data = tables(n, 2)
    starts = ties = paths = longest = 0
    for table in sorted(data):
        def value(mask):
            return (table >> mask) & 1
        zeros, ones = (tuple(1 << i for i in range(n) if value(1 << i) == bit)
                       for bit in (0, 1))
        starts += 1
        if len(zeros) != len(ones):
            require(int(len(ones) > len(zeros)) == value(0), "singleton majority")
            continue
        ties += 1

        def check(lo, hi, used):
            nonlocal longest, paths
            if not lo or not hi:
                # The winning singleton value is the complement of the bit at zero.
                require(bool(lo) == value(0), "pair winner")
                longest = max(longest, used)
                paths += 1
                return
            for a in lo:
                for b in hi:
                    if value(a | b):
                        check(tuple(t for t in lo if t != a), hi, used+1)
                    else:
                        check(lo, tuple(t for t in hi if t != b), used+1)
        check(zeros, ones, n)
    require(starts == 166 and longest == 7 and paths > 0, "all elimination paths")
    return {"tables": starts, "ties": ties, "paths": paths, "max_requests": longest}


def survivor_tests():
    """Check the exact conditional counts used in the two search tails."""
    tests = 0
    for n in (8, 9, 10, 11):
        # The names of the original coordinates are random. Enumerating
        # weight-t subsets on the permuted list gives the exact law for
        # any fixed Y of size t, including names at deleted positions.
        k = 2
        full = list(range(n))
        for pair in range(n//2):
            survivors = [j for j in full if j//2 != pair]
            require(all((j-i) % 2 == 0 for i, j in enumerate(survivors)), "colors")
            for start in (0, 1):
                count = Counter()
                for flags in bits(n):
                    b, hits, probes = start, 0, []
                    for j in survivors:
                        if b == (j+1) % 2:
                            continue
                        probes.append(j)
                        if flags[j]:
                            b ^= 1
                            hits += 1
                        if len(probes) == k:
                            break
                    require(len(probes) == k, "first probes")
                    suffix = sum(flags[j] for j in survivors[-k:])
                    count[sum(flags), hits, 0] += 1
                    count[sum(flags), suffix, 1] += 1
                    tests += 1
                for t in range(n+1):
                    for x in range(k+1):
                        ways = comb(k,x)*comb(n-k,t-x) if t >= x else 0
                        require(count[t,x,0] == count[t,x,1] == ways, "sampling law")
    return tests


def adaptive_code(read, j, off=0):
    """Find a whole cell with at most five recursive calls to child cells."""
    if not j:
        return (read(off),)
    child = {}
    def bit(i):
        require(i not in child, "child read twice")
        child[i] = adaptive_code(read, j-1, off + 12**(j-1)*i)
        return child[i][0]
    a, c = bit(0), bit(2)
    matches = [pat for pat in EDGES if pat[0] == str(a) and pat[2] == str(c)]
    require(len(matches) == 1, "unique edge in face")
    edge, = matches
    third = next(i for i in (1, 3) if edge[i] != "*")
    third_value = bit(third)
    if int(edge[third]) != third_value:
        bit(4-third)
    address = tuple(child[t][0] if t in child else 0 for t in range(4))
    label = INDEX[address]
    answer = bit(4+label)
    pins = [i for i, val in enumerate(EDGES[label]) if val != "*"] + [4+label]
    return ((answer,) + tuple(map(int, f"{label:03b}")) +
            tuple(v for i in pins for v in child[i][1:]))


def compare(inputs, fixed, j):
    """Use just equality until one cell index is found to differ."""
    count = 0
    for data, word in zip(inputs, fixed):
        def read(i):
            nonlocal count
            count += 1
            return data[i]
        if any(read(i) != b for i, b in decode(word, j).items()):
            before = count
            actual = adaptive_code(read, j)
            require(count-before <= 5**j and actual != word, "one full cell")
            return (actual > word) - (actual < word), count
    return 0, count


def comparison_tests(tex):
    rng = Random(2026)
    def complete(code, j):
        data = [rng.randint(0,1) for _ in range(12**j)]
        for i, b in decode(code, j).items():
            data[i] = b
        return tuple(data)
    pic = named_figure(tex, "words")
    raw, = re.findall(r"\\j/\\before/\\after in \{(.*?)\}\{", pic)
    fields = [row.split("/") for row in raw.split(",")]
    fixed = [tuple(map(int, row[1])) for row in fields]
    data = [complete(tuple(map(int, row[2])), 1) for row in fields[:3]]
    data.append(None)  # A read of the skipped last word is an error.
    answer, cost = compare(data, fixed, 1)
    require(answer == -1 and cost <= 21, "third word decides picture")
    for x in bits(12):
        trace = []
        def read(i):
            trace.append(i)
            return x[i]
        word = adaptive_code(read, 1)
        _, target, support = encode(x, 1)
        require(word == target and len(trace) <= 5 and set(support) <= set(trace),
                "gate visits all actual pins")
    addresses = list(product(bits(4), repeat=2))
    tests = mx = 0
    for target in addresses:
        data = [complete(c, 1) for c in target]
        for query in addresses:
            answer, cost = compare(data, query, 1)
            require(answer == (target > query) - (target < query), "lexicographic comparison")
            require(cost <= 13, "two words")
            tests += 1
            mx = max(mx, cost)
    # A fresh code read and a changed comparison at deeper levels.
    for j in (2, 3, 4):
        for _ in range(25):
            x = tuple(rng.randrange(2) for _ in range(12**j))
            _, target, _ = encode(x, j)
            address = list(target)
            i = rng.randrange(len(address))
            address[i] ^= 1
            y = tuple(address)
            answer, cost = compare([x], [y], j)
            require(answer == (target > y) - (target < y), "deep mismatch")
            require(cost <= 4**j + 5**j, "deep search")
            tests += 1
    return {"gates": 1 << 12, "comparisons": tests, "max_two_word_queries": mx}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="save verified ledger")
    args = parser.parse_args()
    tex = SOURCE.read_text(encoding="utf-8")
    out = {"figure5": example(tex), "block_scans": scan_tests(),
           "elimination": singleton_pairs(), "sampling_cases": survivor_tests(),
           "cell_search": comparison_tests(tex)}
    record = json.dumps(out, sort_keys=True, indent=2) + "\n"
    path = Path(__file__).with_suffix(".json")
    if args.write:
        path.write_text(record, encoding="utf-8")
    require(record == path.read_text(encoding="utf-8"), "half.json differs")
    print(record, end="")


if __name__ == "__main__":
    main()
