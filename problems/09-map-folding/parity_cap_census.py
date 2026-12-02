"""Verify the one- and two-column symmetric exterior cap census.

Each record gives either a full mirrored stack with a parity disagreement,
or a parity word impossible on one isolated arm. One center phase suffices
because horizontal reflection exchanges the two alternating phases.
"""

import argparse
import gzip
import json
import shutil
import subprocess
import tempfile
from itertools import product
from pathlib import Path

from asymmetric_capped import OrderCNF, run_solver
from closure import maekawa, problem
from cut_merge import check_order
from register_copy import layer_directions
from strip_join import hinges

HERE = Path(__file__).resolve().parent
CERTIFICATE = HERE / "parity_cap_census.json.gz"
CORE_WIDTH = 26
CORES = {
    0: (
        "001010100101001100111100101101010110101100110000111100000101101"
        "0010000111101001111101001011011110000110111001001101100011011001"
    ),
    2: (
        "001010100101001100111100000010101001011000001111000100000101101"
        "0010000111101010000010110100110001111000111001001100011100010110"
    ),
}
MASKS = tuple(product((0, 1), repeat=3))
PHASE = (0, 1, 0)
LEGAL = ((0, 1), (1, 0), (1, 1))


def encode_labels(width, arrows):
    return "".join(
        str(int(not arrows[a, b]) ^ (sum(divmod(a, width)) % 2))
        for a, b, _ in hinges(3, width)
    )


def capped_arm(core, caps):
    """Build the left arm. Masks run from the outside seam to the core seam."""
    width = CORE_WIDTH + len(caps)
    arrows = {}

    def lift(cell):
        row, column = divmod(cell, CORE_WIDTH)
        return row * width + column + len(caps)

    for a, b in layer_directions(CORE_WIDTH, CORES[core]):
        a, b = lift(a), lift(b)
        arrows[min(a, b), max(a, b)] = int(a < b)
    for column, mask in reversed(tuple(enumerate(caps))):
        for row, forward in enumerate(mask):
            a = row * width + column
            arrows[a, a + 1] = forward
        for row in range(2):
            a = row * width + column
            inner = arrows[a + 1, a + 1 + width]
            arrows[a, a + width] = 1 ^ mask[row] ^ mask[row + 1] ^ inner
    labels = encode_labels(width, arrows)
    assert maekawa(width, labels)
    return width, labels


def mirror(half, labels, phase):
    width = 2 * half
    arrows = {}

    def place(cell, right):
        row, column = divmod(cell, half)
        return row * width + (width - 1 - column if right else column)

    for a, b in layer_directions(half, labels):
        for right in (False, True):
            x, y = place(a, right), place(b, right)
            arrows[min(x, y), max(x, y)] = int(x < y)
    for row, forward in enumerate(phase):
        a = row * width + half - 1
        arrows[a, a + 1] = forward
    return encode_labels(width, arrows)


def marked_pairs(width, depth, right=False):
    """The parity in each frame is the XOR of A<C at local columns 5 and 8."""
    columns = ((5, 8), (18, 21))
    if right:
        columns = tuple(tuple(width - 1 - depth - c for c in cs) for cs in columns)
    else:
        columns = tuple(tuple(depth + c for c in cs) for cs in columns)
    return tuple(tuple((c, c + 2 * width) for c in cs) for cs in columns)


def verify_order(width, labels, depth, order):
    check_order(order, range(3 * width), hinges(3, width))
    ranks = {cell: index for index, cell in enumerate(order)}
    assert all(ranks[a] < ranks[b] for a, b in layer_directions(width, labels))

    def read(right):
        return tuple(
            sum(ranks[a] < ranks[b] for a, b in pairs) % 2
            for pairs in marked_pairs(width, depth, right)
        )

    left, right = read(False), read(True)
    assert left in LEGAL and right in LEGAL and left != right


def verify_exclusion(width, labels, depth, word, solver, checker, directory):
    assert tuple(word) in LEGAL
    cnf = OrderCNF(width, problem(width, labels)[0])
    extra = []
    for pairs, parity in zip(marked_pairs(width, depth), word, strict=True):
        values = [cnf.less(a, b) for a, b in pairs]
        for bits in product((0, 1), repeat=2):
            if sum(bits) % 2 != parity:
                extra.append(
                    tuple(-value if bit else value for value, bit in zip(values, bits))
                )
    matrix = directory / "half.cnf"
    proof = directory / "half.lrat"
    cnf.write(matrix, extra)
    proof.unlink(missing_ok=True)
    run_solver(solver, matrix, 20, proof if checker else None)
    if checker:
        subprocess.run([checker, str(matrix), str(proof)], check=True)


def verify(records, solver, checker, directory):
    remaining = {
        (core, caps)
        for core in CORES
        for depth in (1, 2)
        for caps in product(MASKS, repeat=depth)
    }
    count = {"mismatch": 0, "excluded": 0}
    for core, raw_caps, kind, payload in records:
        caps = tuple(map(tuple, raw_caps))
        remaining.remove((core, caps))
        width, labels = capped_arm(core, caps)
        assert tuple(
            mask for mask in MASKS if maekawa(2 * width, mirror(width, labels, mask))
        ) == (
            PHASE,
            tuple(1 - bit for bit in PHASE),
        )
        if kind == "mismatch":
            verify_order(2 * width, mirror(width, labels, PHASE), len(caps), payload)
        elif kind == "excluded":
            verify_exclusion(
                width, labels, len(caps), payload, solver, checker, directory
            )
        else:
            raise ValueError(f"unknown certificate record {kind!r}")
        count[kind] += 1
    assert not remaining
    print(
        f"Verified {count['mismatch']} explicit disagreement stacks "
        f"and {count['excluded']} impossible isolated-arm words"
    )


def main():
    if not __debug__:
        raise RuntimeError("verification requires Python assertions; run without -O")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--solver", help="path to CaDiCaL")
    parser.add_argument(
        "--lrat-checker", help="independent checker accepting CNF and LRAT paths"
    )
    args = parser.parse_args()
    solver = args.solver or shutil.which("cadical")
    if not solver:
        parser.error("install CaDiCaL or pass --solver")
    with gzip.open(CERTIFICATE, "rt") as source:
        records = json.load(source)
    scratch = HERE / "lean/.build"
    scratch.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="parity-caps-", dir=scratch) as temp:
        verify(records, solver, args.lrat_checker, Path(temp))


if __name__ == "__main__":
    main()
