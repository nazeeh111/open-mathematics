"""Check the proof trees without importing the generator.

A binary input is indexed by an integer. Wire zero is the least significant bit.
Each node gives one failed test. Branch on the first additional exchange.
"""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
from struct import Struct
import lzma

HEADER = Struct("<HI")
HERE = Path(__file__).resolve().parent
EDGES = tuple(combinations(range(10), 2))


def need(ok, message):
    if not ok:
        raise ValueError(message)


def cases():
    """Compute the two-generator orbit, then pair it with its bitwise dual."""
    def shift(word, origin, width=5):
        return word[origin:width] + word[:origin] + word[width+origin:] + word[width:width+origin]

    def mirror(word):
        # Both stages use reversed indices. The second has one extra step.
        return [word[i] for i in (0, 4, 3, 2, 1, 6, 5, 9, 8, 7)]

    def integer(word):
        return sum(bit << i for i, bit in enumerate(word))

    labels = set()
    counts = Counter()
    for word in product([0, 1], repeat=10):
        orbit = {integer(shift(p, i)) for p in (word, mirror(word)) for i in range(5)}
        orbit.update(1023-x for x in tuple(orbit))
        label = min(orbit)
        counts[label] += 1
        labels.add(label)
        need(len(orbit) in (2, 4, 10, 20), "unexpected orbit size")
    need(len(labels) == 68, "case count")
    return sorted(labels), Counter(counts.values())


def cut(code):
    """Build the three matchings and simulate every raw input by lists."""
    rows = [tuple((i, i+1) for i in range(0, 10, 2))]
    locations = rows[0]
    for t in range(2):
        ports = [[] for _ in range(5)]
        for i, pair in enumerate(locations):
            switch = (code >> (5*t+i)) & 1
            ports[i].append(pair[switch])
            ports[(i + 2**t) % 5].append(pair[1-switch])
        locations = tuple(tuple(sorted(p)) for p in ports)
        need(sorted(v for pair in locations for v in pair) == list(range(10)), "invalid row")
        rows.append(locations)
    words = set()
    for sample in product([0, 1], repeat=10):
        z = list(sample)
        for row in rows:
            for i, j in row:
                if z[i] > z[j]:
                    z[i], z[j] = z[j], z[i]
        words.add(sum(b << i for i, b in enumerate(z)))
    return sorted(words)


def check_tree(code, body):
    words = cut(code)
    index = leaves = 0
    unique = set()
    stack = [((), frozenset())]
    while stack:
        required, banned = stack.pop()
        need(index < len(body), "missing branch")
        token = body[index]
        index += 1
        need(token < len(words), "no such test")
        x = words[token]
        unique.add(x)
        value = [(x >> j) & 1 for j in range(10)]
        options = []
        for t in range(4):
            occupied = set()
            for time, a, b in required:
                if time == t:
                    need(a not in occupied and b not in occupied, "clashing gates")
                    occupied.update((a, b))
                    if value[a] > value[b]:
                        value[a], value[b] = 0, 1
            # A new comparator must use idle wires. Their two values are
            # the same before and after the forced gates in this layer.
            for a, b in EDGES:
                if a in occupied or b in occupied or value[a] <= value[b]:
                    continue
                if (t, a, b) not in banned:
                    options.append((t, a, b))
        need(value != sorted(value), "test already sorted")
        if not options:
            leaves += 1
        for i in reversed(range(len(options))):
            child = required + (options[i],)
            stack.append((child, banned.union(options[:i])))
    need(index == len(body), "unread nodes")
    return len(words), index, leaves, len(unique)


def read_trees(data):
    codes, histogram = cases()
    summary = []
    start = 0
    for expected in codes:
        need(start + HEADER.size <= len(data), "missing header")
        code, nodes = HEADER.unpack_from(data, start)
        need(expected == code, "wrong code or missing case")
        start += HEADER.size
        end = start + nodes
        need(end <= len(data), "missing tree")
        summary.append((code, *check_tree(code, data[start:end])))
        start = end
    need(start == len(data), "trailing data")
    return histogram, summary


def verify():
    archive = (HERE / "ten.xz").read_bytes()
    reader = lzma.LZMADecompressor()
    data = reader.decompress(archive, max_length=2_000_000)
    need(reader.eof and not reader.unused_data, "truncated or trailing archive")
    histogram, summary = read_trees(data)
    images, nodes, leaves, tests = list(zip(*summary))[1:]
    print("Orbit sizes and counts", sorted(histogram.items()))
    print(len(nodes), "verified trees,", sum(nodes), "nodes,", sum(leaves), "leaves")
    print("Cut sizes", min(images), max(images), "tree sizes", min(nodes), max(nodes),
          "distinct tests per tree", min(tests), max(tests))
    return summary


if __name__ == "__main__":
    verify()
