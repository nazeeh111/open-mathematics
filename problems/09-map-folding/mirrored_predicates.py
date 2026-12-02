"""Check all cap and center joins for four two-frame predicate cores."""

import argparse
import gzip
import json
import subprocess
import tempfile
from itertools import product
from pathlib import Path

from asymmetric_capped import OrderCNF, run_solver
from clause_bank import FRAMES, build_bank
from closure import maekawa, problem
from guard_transfer import guarded_bank
from register_copy import layer_directions
from strip_join import hinges


def grids():
    width, base, _ = guarded_bank(2)
    frame = FRAMES[2]
    edges = list(hinges(3, width))
    triples = tuple("".join(bits) for bits in product("01", repeat=3))

    def place(cell, side, reverse):
        row, col = divmod(cell, frame.width)
        return (2 - row if reverse else row) * width + 53 - 13 * side - col

    for core, join in enumerate(("010", "101", "111", "000")):
        arrows = {}

        for a, b in layer_directions(width, base):
            low, high = sorted((a % width, b % width))
            if high < 28 or low >= 54:
                arrows[min(a, b), max(a, b)] = a < b
        for side in range(2):
            reverse = core >= 2 and side == 1

            for a, b in layer_directions(frame.width, frame.labels):
                if reverse:
                    a, b = b, a
                x, y = place(a, side, reverse), place(b, side, reverse)
                arrows[min(x, y), max(x, y)] = x < y
        for r, bit in enumerate(join):
            a = r * width + 40
            arrows[a, a + 1] = bit == "0"  # this core is mirrored horizontally
        for mid, cap in product(triples, repeat=2):
            for col, signs in ((27, mid), (53, cap)):
                for r, bit in enumerate(signs):
                    a = r * width + col
                    arrows[a, a + 1] = bit == "1"
            labels = "".join(
                str(int(not arrows[a, b]) ^ (sum(divmod(a, width)) % 2))
                for a, b, _ in edges
            )
            if maekawa(width, labels):
                yield f"{core}-{mid}-{cap}", labels


def left_ports():
    bank = build_bank([2, 2])

    def lift(cell):
        row, col = divmod(cell, 26)
        return row * 56 + col + 2

    return [(lift(a), lift(b)) for triple in bank.readouts for a, b in triple]


def check_positive(labels, orders):
    arcs, pairs = problem(56, labels)
    ports = left_ports()
    right_ports = [(55 - c, 167 - c) for c in (6, 7, 10, 19, 20, 23)]
    neighbors = {}
    left_words = set()
    for order in orders:
        assert sorted(order) == list(range(168))
        rank = {cell: i for i, cell in enumerate(order)}
        assert all(rank[a] < rank[b] for a, b, _ in arcs)
        assert all(
            not (
                rank[a] < rank[c] < rank[b] < rank[d]
                or rank[c] < rank[a] < rank[d] < rank[b]
            )
            for a, b, c, d in pairs
        )
        left = "".join(str(int(rank[a] < rank[b])) for a, b in ports)
        right = "".join(str(int(rank[a] < rank[b])) for a, b in right_ports)
        left_words.add(left)
        # Tag each word by its arm: even an identical bit string denotes
        # two separate vertices when it occurs on opposite sides.
        u, v = ("left", left), ("right", right)
        neighbors.setdefault(u, set()).add(v)
        neighbors.setdefault(v, set()).add(u)
    assert left_words == {f"{a:03b}{b:03b}" for a, b in product(range(7), repeat=2)}

    start = next(iter(neighbors))
    stack, reached = [start], {start}
    while stack:
        for vertex in neighbors[stack.pop()] - reached:
            reached.add(vertex)
            stack.append(vertex)
    return all(("left", word) in reached for word in left_words)


def main():
    if not __debug__:
        raise RuntimeError("verification requires Python assertions; run without -O")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--solver", required=True)
    parser.add_argument("--lrat-checker", required=True)
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    with gzip.open(root / "mirrored_predicate_orders.json.gz", "rt") as data:
        positive = json.load(data)
    fixtures = dict(grids())
    assert (
        len(fixtures) == 16
        and len(positive) == 10
        and positive.keys() <= fixtures.keys()
    )
    scratch = root / "lean/.build"
    scratch.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=scratch) as directory:
        formula = Path(directory) / "grid.cnf"
        proof = Path(directory) / "grid.lrat"
        for key, labels in fixtures.items():
            if key in positive:
                assert check_positive(labels, positive[key])
                print(key, "all 49 left states connected through witnessed right readouts", flush=True)
            else:
                encoding = OrderCNF(56, problem(56, labels)[0])
                encoding.write(formula, [])
                del encoding
                proof.unlink(missing_ok=True)
                run_solver(args.solver, formula, 20, proof)
                subprocess.run([args.lrat_checker, formula, proof], check=True)
                print(key, "no fold", flush=True)


if __name__ == "__main__":
    main()
