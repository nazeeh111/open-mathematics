"""All fourth matching images through 476 after a third cut through 1308.

The census of the third-cut domains is separate. For each of them compact.py
calls collect on the output of the complete fourth-matching enumerator.
"""
from collections import Counter

from catalogue import images, relabel
from covers import words
from projections import require, sorts
from suffix import outputs
from transfer import network

LIMIT = 476
SIZES = (448, 452, 452, 456, 456, 458, 467, 467, 475, 476)
NAMES = ("compact18", "CompactA", "CompactB") + tuple(f"Cut{i}" for i in range(3, 10))


def variants(domain, perfect, limit):
    """Visit every submatching meeting the threshold, once per domain."""
    queue = [row for row, size in perfect.items() if size <= limit]
    visited = set()
    while queue:
        row = queue.pop()
        if row in visited:
            continue
        visited.add(row)
        image, next_sizes = images(domain, row)
        require(len(image) <= limit, "wrong fourth-layer bound")
        if len(row) == 9:
            require(len(image) == perfect[row], "wrong perfect count")
        yield row, image
        for j, size in enumerate(next_sizes):
            if size <= limit:
                queue.append(row[:j]+row[j+1:])


def targets():
    """Tie each refutation to the image of its eleven-layer upper witness."""
    result = {}
    for name, size in zip(NAMES, SIZES, strict=True):
        layers = network(name, 18, 11)
        image = outputs(18, layers[:4])
        require(len(image) == size and len(outputs(18, layers[:3])) <= 1308,
                "witness has wrong cut sizes")
        require(sorts(18, layers), "bad upper witness")
        if name.startswith("Cut") and name != "Cut9":
            require(words(name, 18) == image, "proof and witness disagree")
        result[name] = image
    # Cut9 contains the smaller Compact instance, up to a permutation.
    p = (0, 3, 4, 1, 2, 8, 5, 6, 7) + tuple(range(9, 18))
    require(relabel(result["compact18"], p, 0) < result["Cut9"], "476 inclusion")
    return result


class Census:
    def __init__(self, equivalent):
        self.equivalent = equivalent
        self.targets = targets()
        self.by_size = Counter()
        self.by_orbit = Counter()

    def collect(self, domain, hits):
        for row, image in variants(domain, hits, LIMIT):
            self.by_size[len(image), len(row)] += 1
            names = []
            for name, target in self.targets.items():
                if len(target) != len(image):
                    continue
                if (self.equivalent(18, image, target) is not None or
                        self.equivalent(18, {x ^ 262143 for x in image}, target) is not None):
                    names.append(name)
            require(len(names) == 1, "missing or overlapping fourth-layer class")
            self.by_orbit[names[0]] += 1

    def finish(self):
        expected = {448: 4, 452: 6, 456: 8, 458: 6, 467: 8, 475: 6, 476: 4}
        require(self.by_size == {(size, k): v for size, v in expected.items() for k in (8, 9)},
                "unexpected small fourth layers")
        require(self.by_orbit == dict(zip(NAMES, (8, 6, 6, 8, 8, 12, 8, 8, 12, 8), strict=True)),
                "wrong orbit counts")
        print("Fourth cuts through", LIMIT, "by image class:", dict(self.by_orbit), flush=True)
