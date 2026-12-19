"""A cover for three identical matchings on each row after an initial pair layer."""
from itertools import product
from pathlib import Path
import subprocess
import tempfile

from check import parse_rows
from covers import words
from jointmarks import basis
from projections import matchings, require, sorts
from suffix import instance as formula, outputs

HERE = Path(__file__).resolve().parent
COUNTS = {
    3: ((3, 3, 1), (2, 2, 1), 10),
    4: ((7, 7, 2), (6, 5, 1), 15),
    5: ((19, 19, 4), (45, 42, 4), 39),
    6: ((51, 51, 5), (161, 158, 4), 57),
    7: ((165, 165, 8), (856, 845, 59), 136),
    8: ((513, 513, 12), (3900, 3872, 50), 168),
    9: ((1833, 1833, 22), (26162, 25779, 1790), 504),
}
VOLUMES = (504, 532, 535, 546, 556, 559, 570, 570, 573, 591, 592)
CASES = {f"Rows{i+1}": i for i in (1, 3, 4, 7, 8, 9, 10)}
MAPS = {
    5: ("Full392", (8, 10, 12, 14, 9, 11, 13, 15, 0, 2, 4, 1, 6, 3, 5, 7, 16, 17)),
    6: ("Full399", (8, 2, 4, 6, 1, 3, 5, 16, 0, 10, 12, 14, 9, 11, 13, 7, 15, 17)),
}


def lift(n, row_net):
    pairs = tuple((i, i+1) for i in range(0, 2*n, 2))
    return (pairs,) + tuple(tuple(sorted((2*i+b, 2*j+b) for i, j in row for b in (0, 1)))
                            for row in row_net)


def ternary(n, row_net):
    image = set(product(range(3), repeat=n))
    for row in row_net:
        new = set()
        for word in image:
            value = list(word)
            for i, j in row:
                value[i], value[j] = sorted((word[i], word[j]))
            new.add(tuple(value))
        image = new
    return {sum((0, 2, 3)[k] << (2*i) for i, k in enumerate(word)) for word in image}


def witnesses():
    data = (HERE/"networks/rows-together.txt").read_text().splitlines()
    require(len(data) == len(VOLUMES), "wrong number of row witnesses")
    return [tuple(map(tuple, parse_rows(line.split("|"), 18, 11))) for line in data]


def instance(name):
    net = witnesses()[CASES[name]]
    return formula(18, net[:4], 10)


def cover():
    build = HERE/".build"
    build.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=build, prefix="ternary-", delete=False) as dst:
        exe = Path(dst.name)
    try:
        subprocess.run(["c++", "-O3", "-std=c++17", str(HERE/"ternary.cpp"),
                        "-o", str(exe)], check=True)
        output = subprocess.check_output([str(exe)], text=True).splitlines()
    finally:
        exe.unlink(missing_ok=True)
    it = iter(output)
    found = []
    for n, (two, three, minimum) in COUNTS.items():
        require(next(it) == f"width {n}", "missing width")
        for h, row in ((2, two), (3, three)):
            head, *counts = next(it).split()
            require(head == "layer" and tuple(map(int, counts)) == (h, *row),
                    "incorrect cover counts")
        for j in range(three[2]):
            tag, a, b, c, counts = next(it).split("|")
            size, diagonal = map(int, counts.split())
            require(tag.strip() == "set" and size >= minimum and (j or size == minimum),
                    "wrong minimum")
            if n < 9 or size > 601:
                continue
            q = tuple(map(tuple, parse_rows([a, b, c], n, 3)))
            image = ternary(n, q)
            require(len(image) == size and len(outputs(n, q)) == diagonal and
                    outputs(2*n, lift(n, q)) == image, "row census inconsistent")
            found.append(image)
        print("Three ternary layers", n, two, three, minimum, flush=True)
    require(next(it, None) is None and tuple(map(len, found)) == VOLUMES, "incomplete cover")
    return found


def audit():
    for n in (2, 3, 4):
        for net in product(matchings(range(n)), repeat=2):
            require(ternary(n, net) == outputs(2*n, lift(n, net)), "row control failed")
    images = cover()
    used = set(CASES.values())
    base = outputs(18, basis(3))
    for i, net in enumerate(witnesses()):
        require(sorts(18, net) and outputs(18, net[:4]) == images[i], "invalid upper bound")
        if i in (0, 2):
            require(outputs(18, net[:3]) == base and len(images[i]) <= 539, "cube opening")
            used.add(i)
        if i in MAPS:
            name, order = MAPS[i]
            require(sorted(order) == list(range(18)), "order is not a permutation")
            for x in words(name, 18):
                y = sum((x >> j & 1) << k for j, k in enumerate(order))
                require(y in images[i], "missing row test word")
            used.add(i)
    require(used == set(range(len(images))), "unclassified small row image")
    print("All eleven representatives through 601 have seven-layer witnesses.", flush=True)


if __name__ == "__main__":
    audit()
