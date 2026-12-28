"""Exact small checks for Subcube partitions and decision trees on uniform inputs.

Standard library only.  The default command neither changes the input nor
trusts an optimization solver.  Each inequality is checked with integers.
"""
import argparse
from fractions import Fraction as Q
from itertools import combinations, product
import json
from math import comb
from pathlib import Path
from random import Random
import re

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parent / "uniform.tex"
LEDGER = HERE / "uniform.json"
EDGES = ("*000", "*111", "01*0", "10*1", "001*", "110*", "0*01", "1*10")


def require(test, name):
    if not test:
        raise ValueError(name)


def bits(n):
    return product((0, 1), repeat=n)


def address_table():
    table = {}
    for j, pattern in enumerate(EDGES):
        for v in "01":
            x = tuple(map(int, pattern.replace("*", v)))
            require(x not in table, "overlapping addresses")
            table[x] = j
    require(len(table) == 16, "complete matching")
    return table


INDEX = address_table()


def gate(x):
    return x[4 + INDEX[x[:4]]]


def compare_table(tex):
    section = tex.split(r"\label{matching}", 1)[1].split(r"\end{array}", 1)[0]
    entries = re.findall(r"([1-8])&([01*]{4})", section)
    require(entries == [(str(i+1), a) for i, a in enumerate(EDGES)], "printed edges")
    data, = re.findall(r"\\x/\\y/\\d in \{([^{}]+)\}", tex, re.S)
    axes = ("00", "01", "11", "10")
    cells = []
    for entry in data.split(","):
        col, row, d = map(int, entry.strip().split("/"))
        x = tuple(map(int, axes[row] + axes[col]))
        require(INDEX[x] + 1 == d, "address picture")
        cells.append(x)
    require(len(cells) == len(set(cells)) == 16, "all addresses pictured")
    faces = 0
    for i, j in combinations(range(4), 2):
        for b, c in bits(2):
            labels = [d for a, d in INDEX.items() if a[i] == b and a[j] == c]
            require(sorted(labels.count(z) for z in set(labels)) == [1, 1, 2], "face")
            faces += 1
    return faces


def optimize(n, target, price):
    """A subcube is a ternary number. Digits 0 and 1 pin bits. Digit 2 is free.

    The two arrays of minima optimize different trees. The first tree must
    be exact. The second may stop anywhere and receives a reward of price
    times the absolute bias. Totals count *all* completions of a restriction.
    """
    power = [3**i for i in range(n)]
    states = 3**n
    imbalance = [0] * states
    exact = [0] * states
    net = [0] * states
    for x in bits(n):
        key = sum(k*b for k, b in zip(power, x))
        imbalance[key] = 2*target(x) - 1
    least = n
    x4 = 0
    for key in range(states):
        indices = [v for v in power if (key // v) % 3 == 2]
        size = 1 << len(indices)
        if indices:
            v = indices[0]
            imbalance[key] = imbalance[key-v] + imbalance[key-2*v]
        margin = abs(imbalance[key])
        if margin == size:
            least = min(least, n - len(indices))
            x4 += n - len(indices) == 4
            net[key] = -margin * price.numerator
        else:
            exact[key] = size + min(exact[key-v] + exact[key-2*v] for v in indices)
            # At a leaf choose the better of the two signs. Alternatively read
            # a free bit and combine optimal continuations on both restrictions.
            net[key] = min(-margin * price.numerator, size * price.denominator +
                           min(net[key-v] + net[key-2*v] for v in indices))
    return {"restrictions": states, "least_pins": least, "four_pin_cells": x4,
            "cost": str(Q(exact[-1], 1 << n)), "imbalance": imbalance[-1],
            "min_cost_minus_reward": str(Q(net[-1], (1 << n)*price.denominator))}


def encode(x, height):
    """Return the output bit, the short cell index and all actual pinned positions."""
    if height == 0:
        return x[0], x, [0]
    stride = len(x) // 12
    inner = [encode(x[i*stride:(i+1)*stride], height-1) for i in range(12)]
    outputs = tuple(row[0] for row in inner)
    edge = INDEX[outputs[:4]]
    # Only the four selected blocks need to be recorded.
    chosen = [i for i, bit in enumerate(EDGES[edge]) if bit != "*"] + [4+edge]
    val = outputs[4+edge]
    code = (val,) + tuple(map(int, f"{edge:03b}"))
    pins = []
    for block in chosen:
        _, entry, pos = inner[block]
        code += entry[1:]
        pins.extend([p + block*stride for p in pos])
    return val, code, pins


def decode(code, height, begin=0):
    """Read the output bit of each child from the parent's address pattern."""
    if not height:
        return {begin: code[0]}
    edge = sum(code[1+i] << (2-i) for i in range(3))
    chosen = [(i, int(bit)) for i, bit in enumerate(EDGES[edge]) if bit != "*"]
    chosen.append((4+edge, code[0]))
    step = 4**(height-1) - 1
    pins = {}
    for j, (block, answer) in enumerate(chosen):
        lo = 4 + j*step
        child = (answer,) + code[lo:lo+step]
        pins.update(decode(child, height-1, begin + block*12**(height-1)))
    return pins


def check_encoding():
    rng = Random(27)
    tests = 0
    for j in (1, 2, 3):
        width = 4**j
        # Go through every code in the first two levels, then use longer examples.
        codes = bits(width) if j <= 2 else (tuple(rng.randrange(2) for _ in range(width))
                                            for _ in range(100))
        for code in codes:
            pins = decode(code, j)
            require(len(pins) == width, "codimension")
            free = rng.getrandbits(12**j)
            x = tuple(pins.get(i, (free >> i) & 1) for i in range(12**j))
            val, short, support = encode(x, j)
            require(short == code and val == code[0] and set(support) == pins.keys(),
                    "inverse cell encoding")
            tests += 1
    return tests


def counter(x, k):
    return (x[0] * x[1] * (sum(x[2:5]) % 2)) ^ (sum(x[5:5+k]) % 2)


def paid(x, k):
    """Cost of the actual adaptive strategy for AND of two blocks."""
    a, b = x[:5+k], x[5+k:]

    def one(row, already_read):
        cost = k + 1 + row[0] + 3*row[0]*row[1] - already_read
        return counter(row, k), cost

    rows = ((a, 1), (b, 0)) if not a[0] else ((b, 0), (a, 1))
    total = 1
    for row, read in rows:
        ans, cost = one(row, read)
        total += cost
        if not ans:
            return 0, total
    return 1, total


def composition():
    costs = []
    for k in (1, 2, 3):
        c = k + Q(9, 4)
        z = optimize(5+k, lambda x: counter(x, k), c)
        require(Q(z["cost"]) == c, "inner exact optimum")
        total = 0
        for x in bits(2*(5+k)):
            ans, spent = paid(x, k)
            require(ans == counter(x, k)*counter(x[5+k:], k), "AND output")
            total += spent
        actual = Q(total, 2**(2*(5+k)))
        require(Q(3, 2)*c-actual == c*c-(actual+(Q(3, 4)+k)*c) == Q(1, 16),
                "gain per pair")
        costs.append(str(actual))
    for k in range(1, 8):
        def eq(x):
            return int(len(set(x[:3])) == 1) ^ (sum(x[3:]) % 2)
        price = k + Q(5, 2)
        z = optimize(3+k, eq, price)
        require(Q(z["cost"]) == price and (Q(z["min_cost_minus_reward"]) == 0)
                == (k >= 3), "all-equal cost and bias")
    return costs


def walk(N, word, bit, cap):
    """Return answer, trace (position, new state), and attempted extra read if any."""
    trace = []
    for pos in range(1, N+1):
        if bit == pos % 2:
            continue
        if len(trace) == cap:
            return 0, trace, pos
        if word & (1 << (pos-1)):
            bit ^= 1
        trace.append((pos, bit))
    return bit, trace, None


def scan_tests(tex):
    table, = re.findall(r"\\row/\\i/\\a in \{([^{}]+)\}", tex, re.S)
    diagram = [tuple(map(int, item.split("/"))) for item in table.split(",")]
    pictured = []
    for bit in range(2):
        result, path, extra = walk(8, 7, bit, 5)
        require(result == bit and extra == (None if bit else 8), "printed cap")
        pictured.extend((bit, *step) for step in path)
    require(pictured == diagram, "printed scan")
    tests = 0
    for n in range(1, 17):
        for y in range(1 << n):
            p = y.bit_count()
            for bit in range(2):
                expected = (y.bit_length() % 2 if y else bit)
                ans, path, extra = walk(n, y, bit, (n+p+1)//2)
                require(ans == expected and extra is None, "weight cap")
                require(len(path) == len({i for i, _ in path}), "distinct probes")
                tests += 1
    # At fixed weight, enumerate the whole family of masks. This includes
    # inputs on which the two capped scans disagree.
    n, g, p = 12, 2, 2
    masks = [i for i in range(1 << n) if i.bit_count() == g]
    changes = 0
    for y in range(1 << n):
        base, alt = [walk(n, y, b, (n+p+1)//2)[0] for b in (0, 1)]
        diff = sum((base if y & s else alt) != base for s in masks)
        if not y:
            require(diff == len(masks), "opposite at zero")
        elif y.bit_count() <= p:
            require(diff == 0, "agreement on light sets")
        else:
            require(diff <= comb(n-p-1, g), "mask tail")
            changes += diff
    require(changes > 0, "nonempty exceptional sets")
    return {"capped_runs": tests, "all_mask_pairs": len(masks)*(1 << n),
            "nonempty_disagreements": changes}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="regenerate uniform.json")
    args = parser.parse_args()
    tex = SOURCE.read_text(encoding="utf-8")
    data = {"address_faces": compare_table(tex)}
    witness = optimize(12, gate, Q(9, 2))
    require(witness == {"restrictions": 531441, "least_pins": 4,
                        "four_pin_cells": 16, "cost": "9/2", "imbalance": 0,
                        "min_cost_minus_reward": "0"}, "twelve-bit optimum")
    data["address"] = witness
    data["cell_encoding_checks"] = check_encoding()
    data["cost_on_AND"] = composition()
    data["walk"] = scan_tests(tex)
    saved = json.dumps(data, sort_keys=True, indent=2) + "\n"
    if args.write:
        LEDGER.write_text(saved, encoding="utf-8")
    require(saved == LEDGER.read_text(encoding="utf-8"), "uniform.json differs")
    print(saved, end="")


if __name__ == "__main__":
    main()
