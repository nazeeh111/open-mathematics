"""Audit the reduction of 3,001 third matchings to 130 explicit word sets.

The supplied maps are checked by set equality. For a submatching omitted
from the list we verify its count directly at the first deletion going
above the cutoff. Code here is independent of the map search.
"""
from collections import Counter
from functools import lru_cache
import lzma
from pathlib import Path

from check import parse_rows
from filters import network, representatives
from projections import require
from suffix import outputs

ROOT = Path(__file__).resolve().parent
LIMIT = 1308
N = 18
ALL = (1 << N)-1
LOW = (1 << 9)-1


def table(order):
    """One table for each half of the word."""
    def lookup(dest):
        values = [0]
        for k in dest:
            values.extend([x | 1 << k for x in values])
        return values
    return lookup(order[:9]), lookup(order[9:])


def relabel(words, p, flip):
    require(sorted(p) == list(range(N)) and flip in (0, 1), "invalid image map")
    left, right = table(p)
    return {(left[x & LOW] | right[x >> 9]) ^ (flip * ALL) for x in words}


def images(source, row):
    """Output set and exact sizes for all single gate omissions."""
    p = list(range(N))
    lower = 0
    for i, j in row:
        p[i], p[j] = j, i
        lower |= 1 << i
    left, right = table(p)
    # Ordered pairs use AND on the lower endpoint and OR on the higher.
    # On an idle the partner bit is its own value.
    any_one, any_zero = {}, {}
    for x in source:
        partner = left[x & LOW] | right[x >> 9]
        y = (x & partner) | ((x | partner) & ~lower)
        any_one[y] = any_one.get(y, 0) | x
        any_zero[y] = any_zero.get(y, 0) | ~x
    extra = Counter()
    for y in any_one:
        varying = lower & any_one[y] & any_zero[y]
        while varying:
            bit = varying & -varying
            extra[bit.bit_length()-1] += 1
            varying ^= bit
    return set(any_one), [len(any_one)+extra[i] for i, j in row]


def controls():
    from covers import image_after
    from projections import matchings
    # Check the deletion formula on every partial matching at six wires.
    source = outputs(6, (((0, 1), (2, 3), (4, 5)), ((0, 4), (1, 2), (3, 5))))
    for positions in ((0, 1, 2, 3, 4, 5), (0, 3, 7, 9, 13, 17)):
        words = {sum((x >> i & 1) << j for i, j in enumerate(positions)) for x in source}
        for row in matchings(positions):
            domain, counts = images(words, row)
            require(domain == image_after(words, row), "wrong word simulation")
            require(counts == [len(image_after(words, row[:j]+row[j+1:]))
                               for j in range(len(row))], "wrong omission count")


def entries():
    with lzma.open(ROOT/"proofs/compact-map.txt.xz", "rt") as stream:
        for line in stream:
            idx, size, gates, label, flip, *data = line.split()
            r = int(gates)
            require(0 < int(idx) <= 411 and 0 <= int(label) < 130
                    and 7 <= r <= 9 and len(data) == r+N, "invalid image record")
            row = tuple(sorted(parse_rows([" ".join(data[:r])], N, 1)[0]))
            yield (int(idx), int(size), row, int(label), int(flip),
                   tuple(int(z)-1 for z in data[r:]))


def classes(records):
    """Check every listed full matching and every deletion through 1308."""
    controls()
    keys = representatives(18)[1]
    require(len(records) == len(keys) == 411, "missing third-layer enumeration")
    full = {(j, row): v for j, group in enumerate(records, 1) for row, v in group.items()}
    needed = dict(full)
    found, representatives_by_id, counts = {}, {}, Counter()
    connected = Counter()

    @lru_cache(maxsize=2)
    def initial(index):
        return outputs(N, network(keys[index-1]))

    for idx, size, row, label, flip, order in entries():
        key = (idx, row)
        require(key not in found and size <= LIMIT and key in needed, "unexpected image")
        require(needed[key] == size, "inconsistent image count")
        found[key] = size
        counts[len(row)] += 1
        image, drops = images(initial(idx), row)
        require(len(image) == size, "incorrect third-layer size")
        for j, value in enumerate(drops):
            if value <= LIMIT:
                child = idx, row[:j]+row[j+1:]
                require(needed.setdefault(child, value) == value, "inconsistent deletion")
        if label not in representatives_by_id:
            representatives_by_id[label] = image
        require(relabel(image, order, flip) == representatives_by_id[label],
                "word-set map failed")
        if size == LIMIT:
            require(idx == 116 and len(row) == 9 and min(drops) == 1369,
                    "unexpected equality case")
            connected[label, flip] += 1
    require(found == needed and counts == {7: 30, 8: 784, 9: 2187}, "missing partial matching")
    require(sorted(representatives_by_id) == list(range(130)), "missing image")
    require(len(connected) == 8 and set(connected.values()) == {18}, "wrong connected types")
    distinguish(representatives_by_id, connected)
    print("Third matching coverage:", dict(counts), "giving 130 representatives.", flush=True)
    return representatives_by_id


def distinguish(domains, connected):
    """Use weight-dependent column sums to distinguish the eight images."""
    def signature(words):
        rows = [[0]*(N+1) for _ in range(N)]
        for x in words:
            for i, r in enumerate(rows):
                r[x.bit_count()] += x >> i & 1
        return tuple(sorted(map(tuple, rows)))

    profiles = set()
    representatives = set()
    for label, reverse in connected:
        a = signature(domains[label])
        b = signature({x ^ ALL for x in domains[label]})
        profiles.add(b if reverse else a)
        representatives.add(min(a, b))
    require(len(profiles) == 8 and len(representatives) == 6, "indistinguishable images")
    print("Connected equality has eight images, six up to complementation.", flush=True)
